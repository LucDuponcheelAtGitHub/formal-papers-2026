module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
M. Escobedo, J. J. L. Velázquez, "On the onset of correlations in Wave Turbulence close to
singularities", arXiv:2605.02540 (v1), https://arxiv.org/abs/2605.02540. Original paper
copyright (c) 2026 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import PaperLib.Analysis.Fourier.BochnerPlancherel
public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
public import Papers.arxiv_2605_02540.GaussianInit

import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Group.LIntegral
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Multi-Point Correlation Fourier Transform, Gaussian Pairing, and Reduced `(2, 2)` Form

Formalizes the multi-point Fourier transform definitions, symmetries, Gaussian initial-data
pairings, and translation-invariant `(2, 2)` momentum reduction of Section 2.2 (`\label{S1E10}`,
`\label{S2E1}`–`\label{S2E2}`, lines 444–552 and 756–884) in
M. Escobedo and J. J. L. Velázquez, *On the onset of correlations in Wave Turbulence close to
singularities* (`arXiv:2605.02540v1`).

Working on `Vec3 := EuclideanSpace ℝ (Fin 3)` with product Lebesgue measure and canonical
angular-frequency Bochner–Fourier transforms (`MeasureTheory.bochnerFourier` and
`MeasureTheory.bochnerFourierInv`), this module establishes:
- the 3D Parseval shift identity `integral_bochnerFourier_add_mul_inv` on `SchwartzMap Vec3 ℂ`;
- the `(L, M)`-point correlation Fourier transform `corrFourier`, its tensor
  factorization `corrFourier_mul_prod` and `corrFourier_prodCorr`, single-mode specializations
  `corrFourier_one_zero` and `corrFourier_zero_one`, left/right permutation symmetries, and
  tempered Schwartz duality pairing `corrFourierSchwartzPairing`;
- off-diagonal vanishing `corrFourier_gaussianInitCorr_ne`, the two-variable
  Gaussian shift identity `integral_exp_gaussianShift_eq_bochnerFourier`, and the
  distributional Schwartz-pairing formula `corrFourierSchwartzPairing_gaussianInitCorrDiag`;
- the reduced translation-invariant `(2, 2)` Fourier transform `reducedCorrTwoFourier`, its exact
  momentum-conserving Schwartz-pairing identity `corrFourierSchwartzPairing_reducedCorrTwo`, and
  support hyperplane containment `gaussianSupport_subset_momentumHyperplane`.

## Main declarations

- `Papers.arxiv_2605_02540.integral_bochnerFourier_add_mul_inv`
- `Papers.arxiv_2605_02540.corrFourier`, `Papers.arxiv_2605_02540.corrFourier_mul_prod`,
  `Papers.arxiv_2605_02540.corrFourier_prodCorr`,
  `Papers.arxiv_2605_02540.corrFourier_one_zero`,
  `Papers.arxiv_2605_02540.corrFourier_zero_one`,
  `Papers.arxiv_2605_02540.corrFourier_comp_perm_left`,
  `Papers.arxiv_2605_02540.corrFourier_comp_perm_right`,
  `Papers.arxiv_2605_02540.corrFourierSchwartzPairing`,
  `Papers.arxiv_2605_02540.corrFourierSchwartzPairing_eq_integral_corrFourier`
- `Papers.arxiv_2605_02540.corrFourier_gaussianInitCorr_ne`,
  `Papers.arxiv_2605_02540.integral_exp_gaussianShift_eq_bochnerFourier`,
  `Papers.arxiv_2605_02540.corrFourierSchwartzPairing_gaussianInitCorrDiag`,
  `Papers.arxiv_2605_02540.corrFourierSchwartzPairing_gaussianInitCorr_ne`
- `Papers.arxiv_2605_02540.reducedCorrTwoFourier`,
  `Papers.arxiv_2605_02540.corrFourierSchwartzPairing_reducedCorrTwo`,
  `Papers.arxiv_2605_02540.gaussianSupport_subset_momentumHyperplane`

## Source correspondence & errata

- `PaperHierarchies4CC_copia_5.tex`, Section 2.2:
  - `\label{S1E10}` (lines 444–453): `corrFourier`, `corrFourier_one_zero`, `corrFourier_zero_one`.
  - `\label{S2E2a}` (lines 457–460): `corrFourier_gaussianInitCorr_ne`,
    `corrFourierSchwartzPairing_gaussianInitCorr_ne`.
  - `\label{S2E1}`–`\label{S2E2}` (lines 462–552): `integral_exp_gaussianShift_eq_bochnerFourier`,
    `corrFourierSchwartzPairing_gaussianInitCorrDiag`.
  - Lines 756–766: `corrFourier_comp_perm_left`, `corrFourier_comp_perm_right`.
  - `\label{S3E3}` and lines 783–883: `reducedCorrTwoFourier`,
    `corrFourierSchwartzPairing_reducedCorrTwo`, `gaussianSupport_subset_momentumHyperplane`.
- Errata noted: lines 465 and 478 print `(2π)^{(3/2)(L+M)}` for `F̂_{L,L}(k; ξ; 0)` before
  correcting to `(2π)^{(3/2)(L+L)}` at line 491; line 850 prints `F_{2,2}^{(t)}`
  in the integrand defining `F̂_{2,2}^{(τ)}` where `F_{2,2}^{(τ)}` is intended.
-/

public section

namespace Papers.arxiv_2605_02540

open MeasureTheory Complex
open scoped BigOperators InnerProductSpace FourierTransform

/-! ### Internal analytic helpers for 3D Bochner–Fourier transforms -/

section Helpers

private noncomputable abbrev μVec3Prod3 : Measure (Vec3 × Vec3 × Vec3) :=
  (volume : Measure Vec3).prod ((volume : Measure Vec3).prod (volume : Measure Vec3))

private lemma norm_cexp_neg_I_mul_real (r : ℝ) : ‖Complex.exp (-Complex.I * (r : ℂ))‖ = 1 := by
  rw [show -Complex.I * (r : ℂ) = ((-r : ℝ) : ℂ) * Complex.I by push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I (-r)

private lemma norm_cexp_neg_real_mul_I (r : ℝ) : ‖Complex.exp (-(r : ℂ) * Complex.I)‖ = 1 := by
  rw [show -(r : ℂ) * Complex.I = ((-r : ℝ) : ℂ) * Complex.I by push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I (-r)

private lemma bochnerFourier_vec3_eq (f : Vec3 → ℂ) (k : Vec3) :
    MeasureTheory.bochnerFourier f k = (((2 * Real.pi) ^ (-(3 : ℝ) / 2) : ℝ) : ℂ) *
      ∫ x : Vec3, Complex.exp (-(⟪x, k⟫_ℝ : ℂ) * Complex.I) * f x := by
  rw [MeasureTheory.bochnerFourier_def, finrank_vec3, Complex.real_smul]
  simp only [Nat.cast_ofNat, smul_eq_mul]

private lemma bochnerFourierInv_vec3_eq (f : Vec3 → ℂ) (ξ : Vec3) :
    MeasureTheory.bochnerFourierInv f ξ = (((2 * Real.pi) ^ (-(3 : ℝ) / 2) : ℝ) : ℂ) *
      ∫ x : Vec3, Complex.exp ((⟪x, ξ⟫_ℝ : ℂ) * Complex.I) * f x := by
  rw [MeasureTheory.bochnerFourierInv_def, finrank_vec3, Complex.real_smul]
  simp only [Nat.cast_ofNat, smul_eq_mul]

private lemma two_pi_rpow_mul (a b : ℝ) :
    (((2 * Real.pi) ^ a : ℝ) : ℂ) * (((2 * Real.pi) ^ b : ℝ) : ℂ) =
      (((2 * Real.pi) ^ (a + b) : ℝ) : ℂ) := by
  rw [← Complex.ofReal_mul, ← Real.rpow_add (by positivity)]

private lemma two_pi_rpow_half_mul_neg :
    (((2 * Real.pi) ^ ((3 : ℝ) / 2) : ℝ) : ℂ) *
      (((2 * Real.pi) ^ (-(3 : ℝ) / 2) : ℝ) : ℂ) = 1 := by
  rw [two_pi_rpow_mul]; norm_num

private lemma bochnerFourier_schwartz_eq_smul_fourier (g : SchwartzMap Vec3 ℂ) :
    (fun v : Vec3 ↦ MeasureTheory.bochnerFourier (g : Vec3 → ℂ) v) =
      ((2 * Real.pi) ^ (-(3 : ℝ) / 2) : ℝ) •
        (fun v : Vec3 ↦ (𝓕 g : SchwartzMap Vec3 ℂ) ((2 * Real.pi)⁻¹ • v)) := by
  ext v; rw [MeasureTheory.bochnerFourier_eq_smul_fourier, finrank_vec3, SchwartzMap.fourier_coe]
  simp

private lemma continuous_bochnerFourier_schwartz (g : SchwartzMap Vec3 ℂ) :
    Continuous (fun v : Vec3 ↦ MeasureTheory.bochnerFourier (g : Vec3 → ℂ) v) := by
  rw [bochnerFourier_schwartz_eq_smul_fourier]
  exact continuous_const.smul ((𝓕 g).continuous.comp (continuous_const_smul (2 * Real.pi)⁻¹))

private lemma continuous_bochnerFourierInv_schwartz (g : SchwartzMap Vec3 ℂ) :
    Continuous (fun v : Vec3 ↦ MeasureTheory.bochnerFourierInv (g : Vec3 → ℂ) v) := by
  rw [funext fun v ↦ MeasureTheory.bochnerFourierInv_eq_bochnerFourier_neg (g : Vec3 → ℂ) v]
  exact (continuous_bochnerFourier_schwartz g).comp continuous_neg

private lemma integrable_bochnerFourier_schwartz (g : SchwartzMap Vec3 ℂ) :
    Integrable (fun v : Vec3 ↦ MeasureTheory.bochnerFourier (g : Vec3 → ℂ) v) := by
  rw [bochnerFourier_schwartz_eq_smul_fourier]
  exact ((𝓕 g).integrable.comp_smul (by positivity : (2 * Real.pi)⁻¹ ≠ (0 : ℝ))).smul _

private lemma integrable_bochnerFourierInv_schwartz (g : SchwartzMap Vec3 ℂ) :
    Integrable (fun v : Vec3 ↦ MeasureTheory.bochnerFourierInv (g : Vec3 → ℂ) v) := by
  rw [funext fun v ↦ MeasureTheory.bochnerFourierInv_eq_bochnerFourier_neg (g : Vec3 → ℂ) v]
  exact (integrable_bochnerFourier_schwartz g).comp_neg

private lemma exists_bound_bochnerFourier_schwartz (g : SchwartzMap Vec3 ℂ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ v : Vec3, ‖MeasureTheory.bochnerFourier (g : Vec3 → ℂ) v‖ ≤ C := by
  refine ⟨(2 * Real.pi) ^ (-(3 : ℝ) / 2) * ∫ x : Vec3, ‖g x‖,
    mul_nonneg (by positivity) (integral_nonneg fun _ ↦ norm_nonneg _), fun v ↦ ?_⟩
  rw [bochnerFourier_vec3_eq, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  refine mul_le_mul_of_nonneg_left ((norm_integral_le_integral_norm _).trans_eq ?_) (by positivity)
  exact integral_congr_ae (.of_forall fun x ↦ by
    dsimp only; rw [norm_mul, norm_cexp_neg_real_mul_I, one_mul])

private lemma exists_bound_bochnerFourierInv_schwartz (g : SchwartzMap Vec3 ℂ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ v : Vec3, ‖MeasureTheory.bochnerFourierInv (g : Vec3 → ℂ) v‖ ≤ C := by
  obtain ⟨C, hC0, hC⟩ := exists_bound_bochnerFourier_schwartz g
  exact ⟨C, hC0, fun v ↦ by
    rw [MeasureTheory.bochnerFourierInv_eq_bochnerFourier_neg]; exact hC (-v)⟩

private lemma integral_exp_neg_bochnerFourierInv_schwartz (h : SchwartzMap Vec3 ℂ) (z : Vec3) :
    (∫ v : Vec3, Complex.exp (-(⟪z, v⟫_ℝ : ℂ) * Complex.I) *
        MeasureTheory.bochnerFourierInv (h : Vec3 → ℂ) v) =
      (((2 * Real.pi) ^ ((3 : ℝ) / 2) : ℝ) : ℂ) * h z := by
  have hinv := MeasureTheory.Lp.bochnerFourier_bochnerFourier_neg_schwartz h z
  rw [bochnerFourier_vec3_eq] at hinv
  have hrew : (∫ v : Vec3, Complex.exp (-(⟪z, v⟫_ℝ : ℂ) * Complex.I) *
        MeasureTheory.bochnerFourierInv (h : Vec3 → ℂ) v) =
      ∫ v : Vec3, Complex.exp (-(⟪v, z⟫_ℝ : ℂ) * Complex.I) *
        MeasureTheory.bochnerFourier (h : Vec3 → ℂ) (-v) :=
    integral_congr_ae (.of_forall fun v ↦ by
      dsimp only; rw [real_inner_comm, MeasureTheory.bochnerFourierInv_eq_bochnerFourier_neg])
  rw [hrew, ← one_mul (∫ v, _), ← two_pi_rpow_half_mul_neg, mul_assoc, hinv]

/-- 3D Bochner–Fourier shift-convolution identity on Schwartz test functions:
`∫ dy (bochnerFourier φ (w + y)) (bochnerFourierInv ψ y) = ∫ dk exp(-i ⟪w, k⟫) φ(k) ψ(k)`. -/
theorem integral_bochnerFourier_add_mul_inv (φ ψ : SchwartzMap Vec3 ℂ) (w : Vec3) :
    (∫ y : Vec3, MeasureTheory.bochnerFourier (φ : Vec3 → ℂ) (w + y) *
        MeasureTheory.bochnerFourierInv (ψ : Vec3 → ℂ) y) =
      ∫ k : Vec3, Complex.exp (-(⟪w, k⟫_ℝ : ℂ) * Complex.I) * (φ k * ψ k) := by
  have hFψ := integrable_bochnerFourierInv_schwartz ψ
  have hrew : (∫ y : Vec3, MeasureTheory.bochnerFourier (φ : Vec3 → ℂ) (w + y) *
        MeasureTheory.bochnerFourierInv (ψ : Vec3 → ℂ) y) =
      (((2 * Real.pi) ^ (-(3 : ℝ) / 2) : ℝ) : ℂ) * ∫ y : Vec3, ∫ k : Vec3,
        Complex.exp (-(⟪k, w + y⟫_ℝ : ℂ) * Complex.I) * φ k *
          MeasureTheory.bochnerFourierInv (ψ : Vec3 → ℂ) y := by
    rw [← integral_const_mul]
    refine integral_congr_ae (.of_forall fun y ↦ ?_)
    dsimp only; rw [bochnerFourier_vec3_eq (φ : Vec3 → ℂ), mul_assoc, ← integral_mul_const]
  have hjoint : Integrable (fun q : Vec3 × Vec3 ↦
      Complex.exp (-(⟪q.2, w + q.1⟫_ℝ : ℂ) * Complex.I) * φ q.2 *
        MeasureTheory.bochnerFourierInv (ψ : Vec3 → ℂ) q.1) :=
    (hFψ.norm.mul_prod φ.integrable.norm).mono'
      (((Continuous.aestronglyMeasurable (by fun_prop)).mul
          φ.integrable.aestronglyMeasurable.comp_snd).mul hFψ.aestronglyMeasurable.comp_fst)
      (.of_forall fun q ↦ by rw [norm_mul, norm_mul, norm_cexp_neg_real_mul_I, one_mul, mul_comm])
  rw [hrew, integral_integral_swap hjoint]
  have hk : ∀ k : Vec3,
      (∫ y : Vec3, Complex.exp (-(⟪k, w + y⟫_ℝ : ℂ) * Complex.I) * φ k *
          MeasureTheory.bochnerFourierInv (ψ : Vec3 → ℂ) y) =
        (((2 * Real.pi) ^ ((3 : ℝ) / 2) : ℝ) : ℂ) *
          (Complex.exp (-(⟪w, k⟫_ℝ : ℂ) * Complex.I) * (φ k * ψ k)) := by
    intro k
    have hs : (fun y ↦ Complex.exp (-(⟪k, w + y⟫_ℝ : ℂ) * Complex.I) * φ k *
          MeasureTheory.bochnerFourierInv (ψ : Vec3 → ℂ) y) =
        fun y ↦ (Complex.exp (-(⟪w, k⟫_ℝ : ℂ) * Complex.I) * φ k) *
          (Complex.exp (-(⟪k, y⟫_ℝ : ℂ) * Complex.I) *
            MeasureTheory.bochnerFourierInv (ψ : Vec3 → ℂ) y) := by
      ext y
      have hkw : ⟪k, w + y⟫_ℝ = ⟪w, k⟫_ℝ + ⟪k, y⟫_ℝ := by
        rw [inner_add_right, real_inner_comm k w]
      rw [hkw, Complex.ofReal_add, show -((⟪w, k⟫_ℝ : ℂ) + (⟪k, y⟫_ℝ : ℂ)) * Complex.I =
        -(⟪w, k⟫_ℝ : ℂ) * Complex.I + -(⟪k, y⟫_ℝ : ℂ) * Complex.I by ring, Complex.exp_add]; ring
    rw [hs, integral_const_mul, integral_exp_neg_bochnerFourierInv_schwartz ψ k]; ring
  simp_rw [hk]
  rw [integral_const_mul, ← mul_assoc, mul_comm (((2 * Real.pi) ^ (-(3 : ℝ) / 2) : ℝ) : ℂ),
    two_pi_rpow_half_mul_neg, one_mul]

private lemma integrable_fin_vec3_prod {n : ℕ} {f : Fin n → Vec3 → ℂ}
    (hf : ∀ i : Fin n, Integrable (f i)) :
    Integrable (fun x : Fin n → Vec3 ↦ ∏ i : Fin n, f i (x i)) := by
  rw [MeasureTheory.volume_pi]; exact Integrable.fintype_prod_dep hf

private lemma integrable_phase_mul {α : Type*} [TopologicalSpace α] [MeasurableSpace α]
    [BorelSpace α] {μ : Measure α} {θ : α → ℝ} {f : α → ℂ}
    (hθ : Continuous θ) (hf : Integrable f μ) :
    Integrable (fun x ↦ Complex.exp (-Complex.I * (θ x : ℂ)) * f x) μ := by
  have hcont : Continuous (fun x ↦ Complex.exp (-Complex.I * (θ x : ℂ))) :=
    Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp hθ))
  exact hf.norm.mono' (hcont.aestronglyMeasurable.mul hf.aestronglyMeasurable)
    (.of_forall fun x ↦ by rw [norm_mul, norm_cexp_neg_I_mul_real, one_mul])

private lemma integral_vec3Prod3_eq_iter {f : Vec3 × Vec3 × Vec3 → ℂ}
    (hf : Integrable f μVec3Prod3) :
    (∫ p : Vec3 × Vec3 × Vec3, f p ∂μVec3Prod3) =
      ∫ x₁ : Vec3, ∫ x₂ : Vec3, ∫ y₁ : Vec3, f (x₁, x₂, y₁) := by
  rw [integral_prod _ hf]
  refine integral_congr_ae ?_
  filter_upwards [hf.prod_right_ae] with x₁ hx₁
  exact integral_prod _ hx₁

private lemma integrable_schwartz_four_momentum (φ₁ φ₂ ψ₁ ψ₂ : SchwartzMap Vec3 ℂ) :
    Integrable (fun q : Vec3 × Vec3 × Vec3 ↦
      φ₁ q.1 * φ₂ q.2.1 * ψ₁ q.2.2 * ψ₂ (q.1 + q.2.1 - q.2.2)) μVec3Prod3 := by
  have h23 : Integrable (fun r : Vec3 × Vec3 ↦ φ₂ r.1 * ψ₁ r.2)
      ((volume : Measure Vec3).prod (volume : Measure Vec3)) :=
    φ₂.integrable.mul_prod ψ₁.integrable
  have hΦ : Integrable (fun q : Vec3 × Vec3 × Vec3 ↦ φ₁ q.1 * φ₂ q.2.1 * ψ₁ q.2.2) μVec3Prod3 :=
    (φ₁.integrable.mul_prod h23).congr (.of_forall fun q ↦ by ring)
  exact (hΦ.norm.const_mul (SchwartzMap.seminorm ℝ 0 0 ψ₂)).mono'
    (hΦ.aestronglyMeasurable.mul
      (ψ₂.continuous.comp ((continuous_fst.add (continuous_fst.comp continuous_snd)).sub
        (continuous_snd.comp continuous_snd))).aestronglyMeasurable)
    (.of_forall fun q ↦ by
      rw [norm_mul, mul_comm (SchwartzMap.seminorm ℝ 0 0 ψ₂)]
      exact mul_le_mul_of_nonneg_left (SchwartzMap.norm_le_seminorm ℝ ψ₂ _) (norm_nonneg _))

end Helpers

/-! ### Multi-point correlation Fourier transform and symmetries -/

section CorrFourier

/-- Multi-point `(L, M)` correlation Fourier transform:
`F̂_{L,M}(k; ξ) = (2π)^{-3(L+M)/2} ∫ dx ∫ dy exp(-i(∑_j ⟪k_j, x_j⟫ - ∑_ℓ ⟪ξ_ℓ, y_ℓ⟫)) F(x; y)`. -/
noncomputable def corrFourier {L M : ℕ} (F : (Fin L → Vec3) → (Fin M → Vec3) → ℂ)
    (k : Fin L → Vec3) (ξ : Fin M → Vec3) : ℂ :=
  ((2 * Real.pi) ^ (-(3 : ℝ) * ((L + M : ℕ) : ℝ) / 2) : ℝ) •
    ∫ x : Fin L → Vec3, ∫ y : Fin M → Vec3,
      Complex.exp (-Complex.I *
        (((∑ j : Fin L, inner ℝ (k j) (x j)) - (∑ ℓ : Fin M, inner ℝ (ξ ℓ) (y ℓ)) : ℝ) : ℂ)) *
        F x y

/-- Unfolding lemma for `corrFourier`. -/
theorem corrFourier_def {L M : ℕ} (F : (Fin L → Vec3) → (Fin M → Vec3) → ℂ)
    (k : Fin L → Vec3) (ξ : Fin M → Vec3) :
    corrFourier F k ξ = ((2 * Real.pi) ^ (-(3 : ℝ) * ((L + M : ℕ) : ℝ) / 2) : ℝ) •
      ∫ x : Fin L → Vec3, ∫ y : Fin M → Vec3,
        Complex.exp (-Complex.I *
          (((∑ j : Fin L, inner ℝ (k j) (x j)) - (∑ ℓ : Fin M, inner ℝ (ξ ℓ) (y ℓ)) : ℝ) : ℂ)) *
          F x y := by rw [corrFourier]

/-- Evaluation formula for `corrFourier`. -/
@[simp, grind =]
theorem corrFourier_apply {L M : ℕ} (F : (Fin L → Vec3) → (Fin M → Vec3) → ℂ)
    (k : Fin L → Vec3) (ξ : Fin M → Vec3) :
    corrFourier F k ξ = ((2 * Real.pi) ^ (-(3 : ℝ) * ((L + M : ℕ) : ℝ) / 2) : ℝ) •
      ∫ x : Fin L → Vec3, ∫ y : Fin M → Vec3,
        Complex.exp (-Complex.I *
          (((∑ j : Fin L, inner ℝ (k j) (x j)) - (∑ ℓ : Fin M, inner ℝ (ξ ℓ) (y ℓ)) : ℝ) : ℂ)) *
          F x y := by rw [corrFourier]

/-- `corrFourier` of the identically zero correlation function vanishes. -/
theorem corrFourier_zero {L M : ℕ} (k : Fin L → Vec3) (ξ : Fin M → Vec3) :
    corrFourier (fun (_ : Fin L → Vec3) (_ : Fin M → Vec3) ↦ (0 : ℂ)) k ξ = 0 := by simp

private lemma corrFourier_phase_split {L M : ℕ} (k x : Fin L → Vec3) (ξ y : Fin M → Vec3) :
    Complex.exp (-Complex.I *
        (((∑ j : Fin L, inner ℝ (k j) (x j)) - (∑ ℓ : Fin M, inner ℝ (ξ ℓ) (y ℓ)) : ℝ) : ℂ)) =
      (∏ j : Fin L, Complex.exp (-(⟪x j, k j⟫_ℝ : ℂ) * Complex.I)) *
        (∏ ℓ : Fin M, Complex.exp ((⟪y ℓ, ξ ℓ⟫_ℝ : ℂ) * Complex.I)) := by
  rw [← Complex.exp_sum, ← Complex.exp_sum, ← Complex.exp_add]; congr 1
  simp only [Complex.ofReal_sub, Complex.ofReal_sum, mul_sub, Finset.mul_sum]
  rw [Finset.sum_congr rfl fun j _ ↦ (by rw [real_inner_comm]; ring :
      -Complex.I * (⟪k j, x j⟫_ℝ : ℂ) = -(⟪x j, k j⟫_ℝ : ℂ) * Complex.I),
    show (∑ ℓ : Fin M, -Complex.I * (⟪ξ ℓ, y ℓ⟫_ℝ : ℂ)) =
      -(∑ ℓ : Fin M, (⟪y ℓ, ξ ℓ⟫_ℝ : ℂ) * Complex.I) by
        rw [← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun ℓ _ ↦ by rw [real_inner_comm]; ring,
    sub_neg_eq_add]

/-- Factorization of `corrFourier` on a tensor product `(∏_j a_j(x_j)) (∏_ℓ b_ℓ(y_ℓ))` into the
product of 3D forward and inverse Bochner–Fourier transforms. -/
theorem corrFourier_mul_prod {L M : ℕ} (a : Fin L → Vec3 → ℂ) (b : Fin M → Vec3 → ℂ)
    (k : Fin L → Vec3) (ξ : Fin M → Vec3) :
    corrFourier (fun x y ↦ (∏ j : Fin L, a j (x j)) * (∏ ℓ : Fin M, b ℓ (y ℓ))) k ξ =
      (∏ j : Fin L, MeasureTheory.bochnerFourier (a j) (k j)) *
        (∏ ℓ : Fin M, MeasureTheory.bochnerFourierInv (b ℓ) (ξ ℓ)) := by
  rw [corrFourier_def]
  have hsplit : ∀ (x : Fin L → Vec3) (y : Fin M → Vec3),
      Complex.exp (-Complex.I *
          (((∑ j : Fin L, inner ℝ (k j) (x j)) - (∑ ℓ : Fin M, inner ℝ (ξ ℓ) (y ℓ)) : ℝ) : ℂ)) *
          ((∏ j : Fin L, a j (x j)) * (∏ ℓ : Fin M, b ℓ (y ℓ))) =
        (∏ j : Fin L, Complex.exp (-(⟪x j, k j⟫_ℝ : ℂ) * Complex.I) * a j (x j)) *
          (∏ ℓ : Fin M, Complex.exp ((⟪y ℓ, ξ ℓ⟫_ℝ : ℂ) * Complex.I) * b ℓ (y ℓ)) := fun x y ↦ by
    rw [corrFourier_phase_split, mul_mul_mul_comm, Finset.prod_mul_distrib, Finset.prod_mul_distrib]
  simp_rw [hsplit, integral_const_mul]
  rw [integral_mul_const,
    MeasureTheory.integral_fin_nat_prod_volume_eq_prod
      (fun j xj ↦ Complex.exp (-(⟪xj, k j⟫_ℝ : ℂ) * Complex.I) * a j xj),
    MeasureTheory.integral_fin_nat_prod_volume_eq_prod
      (fun ℓ yℓ ↦ Complex.exp ((⟪yℓ, ξ ℓ⟫_ℝ : ℂ) * Complex.I) * b ℓ yℓ)]
  let r : ℝ := (2 * Real.pi) ^ (-(3 : ℝ) / 2)
  have hpi : (0 : ℝ) < 2 * Real.pi := by positivity
  have hr_eq : ((2 * Real.pi) ^ (-(3 : ℝ) * ((L + M : ℕ) : ℝ) / 2) : ℝ) = r ^ L * r ^ M := by
    dsimp only [r]
    rw [← Real.rpow_natCast _ L, ← Real.rpow_natCast _ M,
      ← Real.rpow_mul hpi.le, ← Real.rpow_mul hpi.le, ← Real.rpow_add hpi]
    congr 1; push_cast; ring
  rw [hr_eq, Complex.real_smul, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_pow,
    mul_mul_mul_comm]
  congr 1
  · rw [show ((r : ℂ) ^ L) = ∏ _j : Fin L, (r : ℂ) by simp, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun j _ ↦ (bochnerFourier_vec3_eq (a j) (k j)).symm
  · rw [show ((r : ℂ) ^ M) = ∏ _ℓ : Fin M, (r : ℂ) by simp, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun ℓ _ ↦ (bochnerFourierInv_vec3_eq (b ℓ) (ξ ℓ)).symm

/-- Factorization of `corrFourier` applied to the deterministic field product `prodCorr u L M t`. -/
theorem corrFourier_prodCorr (u : ℝ → Vec3 → ℂ) (L M : ℕ) (t : ℝ)
    (k : Fin L → Vec3) (ξ : Fin M → Vec3) :
    corrFourier (prodCorr u L M t) k ξ =
      (∏ j : Fin L, MeasureTheory.bochnerFourier (fun x ↦ starRingEnd ℂ (u t x)) (k j)) *
        (∏ ℓ : Fin M, MeasureTheory.bochnerFourierInv (u t) (ξ ℓ)) := by
  have hfun : prodCorr u L M t =
      fun x y ↦ (∏ j : Fin L, starRingEnd ℂ (u t (x j))) * (∏ ℓ : Fin M, u t (y ℓ)) :=
    funext fun x ↦ funext fun y ↦ prodCorr_def u L M t x y
  rw [hfun]
  exact corrFourier_mul_prod (fun _ x ↦ starRingEnd ℂ (u t x)) (fun _ y ↦ u t y) k ξ

/-- Single-variable `(1, 0)` specialization of `corrFourier` to `MeasureTheory.bochnerFourier`. -/
theorem corrFourier_one_zero (f : Vec3 → ℂ) (k : Fin 1 → Vec3) :
    corrFourier (fun x _ ↦ f (x 0)) k ![] = MeasureTheory.bochnerFourier f (k 0) := by
  simpa using corrFourier_mul_prod (fun (_ : Fin 1) ↦ f) (fun (_ : Fin 0) _ ↦ (1 : ℂ)) k ![]

/-- Single-variable `(0, 1)` specialization of `corrFourier` to
`MeasureTheory.bochnerFourierInv`. -/
theorem corrFourier_zero_one (g : Vec3 → ℂ) (ξ : Fin 1 → Vec3) :
    corrFourier (fun _ y ↦ g (y 0)) ![] ξ = MeasureTheory.bochnerFourierInv g (ξ 0) := by
  simpa using corrFourier_mul_prod (fun (_ : Fin 0) _ ↦ (1 : ℂ)) (fun (_ : Fin 1) ↦ g) ![] ξ

/-- Left permutation symmetry of `corrFourier`. -/
theorem corrFourier_comp_perm_left {L M : ℕ} {F : (Fin L → Vec3) → (Fin M → Vec3) → ℂ}
    (σ : Equiv.Perm (Fin L)) (hF : ∀ x y, F (x ∘ σ) y = F x y)
    (k : Fin L → Vec3) (ξ : Fin M → Vec3) :
    corrFourier F (k ∘ σ) ξ = corrFourier F k ξ := by
  rw [corrFourier_def, corrFourier_def]; congr 1
  have hmp := MeasureTheory.volume_measurePreserving_piCongrLeft (fun _ : Fin L ↦ Vec3) σ.symm
  rw [← hmp.integral_comp']
  refine integral_congr_ae (.of_forall fun x ↦ integral_congr_ae (.of_forall fun y ↦ ?_))
  dsimp only [Function.comp_apply]
  have he : MeasurableEquiv.piCongrLeft (fun _ : Fin L ↦ Vec3) σ.symm x = x ∘ σ := by
    ext j; simp [MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft]
  rw [he, hF x y]; simp_rw [Function.comp_apply]
  rw [Equiv.sum_comp σ (fun i ↦ inner ℝ (k i) (x i))]

/-- Right permutation symmetry of `corrFourier`. -/
theorem corrFourier_comp_perm_right {L M : ℕ} {F : (Fin L → Vec3) → (Fin M → Vec3) → ℂ}
    (τ : Equiv.Perm (Fin M)) (hF : ∀ x y, F x (y ∘ τ) = F x y)
    (k : Fin L → Vec3) (ξ : Fin M → Vec3) :
    corrFourier F k (ξ ∘ τ) = corrFourier F k ξ := by
  rw [corrFourier_def, corrFourier_def]; congr 1
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  dsimp only
  have hmp := MeasureTheory.volume_measurePreserving_piCongrLeft (fun _ : Fin M ↦ Vec3) τ.symm
  rw [← hmp.integral_comp']
  refine integral_congr_ae (.of_forall fun y ↦ ?_)
  dsimp only [Function.comp_apply]
  have he : MeasurableEquiv.piCongrLeft (fun _ : Fin M ↦ Vec3) τ.symm y = y ∘ τ := by
    ext ℓ; simp [MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft]
  rw [he, hF x y]; simp_rw [Function.comp_apply]
  rw [Equiv.sum_comp τ (fun i ↦ inner ℝ (ξ i) (y i))]

/-- Tempered distributional pairing of `\widehat{F_{L,M}}` against factorized Schwartz test
functions `(∏_j φ_j(k_j)) (∏_ℓ ψ_ℓ(ξ_ℓ))` via Parseval duality. -/
noncomputable def corrFourierSchwartzPairing {L M : ℕ}
    (F : (Fin L → Vec3) → (Fin M → Vec3) → ℂ)
    (φ : Fin L → SchwartzMap Vec3 ℂ) (ψ : Fin M → SchwartzMap Vec3 ℂ) : ℂ :=
  ∫ y : Fin M → Vec3, ∫ x : Fin L → Vec3, F x y * corrFourier
    (fun k ξ ↦ (∏ j : Fin L, (φ j : Vec3 → ℂ) (k j)) * (∏ ℓ : Fin M, (ψ ℓ : Vec3 → ℂ) (ξ ℓ))) x y

/-- Unfolding lemma for `corrFourierSchwartzPairing`. -/
theorem corrFourierSchwartzPairing_def {L M : ℕ} (F : (Fin L → Vec3) → (Fin M → Vec3) → ℂ)
    (φ : Fin L → SchwartzMap Vec3 ℂ) (ψ : Fin M → SchwartzMap Vec3 ℂ) :
    corrFourierSchwartzPairing F φ ψ = ∫ y : Fin M → Vec3, ∫ x : Fin L → Vec3,
      F x y * corrFourier (fun k ξ ↦ (∏ j : Fin L, (φ j : Vec3 → ℂ) (k j)) *
        (∏ ℓ : Fin M, (ψ ℓ : Vec3 → ℂ) (ξ ℓ))) x y := by rw [corrFourierSchwartzPairing]

/-- Evaluation formula for `corrFourierSchwartzPairing`. -/
@[simp, grind =]
theorem corrFourierSchwartzPairing_apply {L M : ℕ} (F : (Fin L → Vec3) → (Fin M → Vec3) → ℂ)
    (φ : Fin L → SchwartzMap Vec3 ℂ) (ψ : Fin M → SchwartzMap Vec3 ℂ) :
    corrFourierSchwartzPairing F φ ψ = ∫ y : Fin M → Vec3, ∫ x : Fin L → Vec3,
      F x y * corrFourier (fun k ξ ↦ (∏ j : Fin L, (φ j : Vec3 → ℂ) (k j)) *
        (∏ ℓ : Fin M, (ψ ℓ : Vec3 → ℂ) (ξ ℓ))) x y := by rw [corrFourierSchwartzPairing]

/-- Whenever `F` is integrable on `(Fin L → Vec3) × (Fin M → Vec3)`, `corrFourierSchwartzPairing`
agrees with the literal `(k, ξ)` integral of `corrFourier F k ξ` against `φ ⊗ ψ`. -/
theorem corrFourierSchwartzPairing_eq_integral_corrFourier {L M : ℕ}
    {F : (Fin L → Vec3) → (Fin M → Vec3) → ℂ} (hF : Integrable (Function.uncurry F))
    (φ : Fin L → SchwartzMap Vec3 ℂ) (ψ : Fin M → SchwartzMap Vec3 ℂ) :
    corrFourierSchwartzPairing F φ ψ = ∫ k : Fin L → Vec3, ∫ ξ : Fin M → Vec3,
      corrFourier F k ξ * ((∏ j : Fin L, (φ j : Vec3 → ℂ) (k j)) *
        (∏ ℓ : Fin M, (ψ ℓ : Vec3 → ℂ) (ξ ℓ))) := by
  let μLM : Measure ((Fin L → Vec3) × (Fin M → Vec3)) :=
    (volume : Measure (Fin L → Vec3)).prod (volume : Measure (Fin M → Vec3))
  have hF_μ : Integrable (Function.uncurry F) μLM := hF
  let Φ : (Fin L → Vec3) → ℂ := fun k ↦ ∏ j : Fin L, (φ j : Vec3 → ℂ) (k j)
  let Ψ : (Fin M → Vec3) → ℂ := fun ξ ↦ ∏ ℓ : Fin M, (ψ ℓ : Vec3 → ℂ) (ξ ℓ)
  have hΦΨ : Integrable (fun q : (Fin L → Vec3) × (Fin M → Vec3) ↦ Φ q.1 * Ψ q.2) μLM :=
    (integrable_fin_vec3_prod fun j ↦ (φ j).integrable).mul_prod
      (integrable_fin_vec3_prod fun ℓ ↦ (ψ ℓ).integrable)
  let c : ℂ := (((2 * Real.pi) ^ (-(3 : ℝ) * ((L + M : ℕ) : ℝ) / 2) : ℝ) : ℂ)
  let θ : ((Fin L → Vec3) × (Fin M → Vec3)) → ((Fin L → Vec3) × (Fin M → Vec3)) → ℝ :=
    fun p q ↦ (∑ j : Fin L, inner ℝ (q.1 j) (p.1 j)) - (∑ ℓ : Fin M, inner ℝ (q.2 ℓ) (p.2 ℓ))
  have hθ_symm : ∀ p q, θ p q = θ q p := fun p q ↦ by
    dsimp only [θ]; congr 1 <;> exact Finset.sum_congr rfl fun _ _ ↦ real_inner_comm _ _
  have hjoint : Integrable (fun r : ((Fin L → Vec3) × (Fin M → Vec3)) ×
      ((Fin L → Vec3) × (Fin M → Vec3)) ↦
      c * Complex.exp (-Complex.I * (θ r.1 r.2 : ℂ)) * F r.1.1 r.1.2 *
        (Φ r.2.1 * Ψ r.2.2)) (μLM.prod μLM) :=
    ((hF_μ.norm.const_mul ‖c‖).mul_prod hΦΨ.norm).mono'
      ((((continuous_const.mul (by dsimp only [θ]; fun_prop)).aestronglyMeasurable).mul
          hF_μ.aestronglyMeasurable.comp_fst).mul hΦΨ.aestronglyMeasurable.comp_snd)
      (.of_forall fun r ↦ by
        dsimp only [Function.uncurry]
        rw [norm_mul, norm_mul, norm_mul, norm_cexp_neg_I_mul_real, mul_one])
  have hL_in : ∀ p, F p.1 p.2 * corrFourier (fun k ξ ↦ Φ k * Ψ ξ) p.1 p.2 =
      ∫ q, c * Complex.exp (-Complex.I * (θ p q : ℂ)) * F p.1 p.2 * (Φ q.1 * Ψ q.2) ∂μLM := by
    intro p
    have hint := integrable_phase_mul (θ := fun q ↦ θ q p) (by dsimp only [θ]; fun_prop) hΦΨ
    rw [corrFourier_def, Complex.real_smul, ← integral_prod _ hint,
      ← integral_const_mul, ← integral_const_mul]
    exact integral_congr_ae (.of_forall fun q ↦ by dsimp only [c]; rw [hθ_symm q p]; ring)
  have hR_in : ∀ q, corrFourier F q.1 q.2 * (Φ q.1 * Ψ q.2) =
      ∫ p, c * Complex.exp (-Complex.I * (θ p q : ℂ)) * F p.1 p.2 * (Φ q.1 * Ψ q.2) ∂μLM := by
    intro q
    have hint : Integrable (fun p : (Fin L → Vec3) × (Fin M → Vec3) ↦
        Complex.exp (-Complex.I * (θ p q : ℂ)) * F p.1 p.2) μLM :=
      integrable_phase_mul (θ := fun p ↦ θ p q) (by dsimp only [θ]; fun_prop) hF_μ
    rw [corrFourier_def, Complex.real_smul, ← integral_prod _ hint,
      ← integral_const_mul, ← integral_mul_const]
    exact integral_congr_ae (.of_forall fun p ↦ by dsimp only [c, θ]; ring)
  rw [corrFourierSchwartzPairing_def,
    ← integral_prod_symm _ (hjoint.integral_prod_left.congr (.of_forall fun p ↦ (hL_in p).symm)),
    integral_congr_ae (.of_forall hL_in), integral_integral_swap hjoint,
    ← integral_congr_ae (.of_forall hR_in),
    integral_prod _ (hjoint.swap.integral_prod_left.congr (.of_forall fun q ↦ (hR_in q).symm))]

end CorrFourier

/-! ### Fourier Gaussian initial pairing (`\label{S2E2a}`, `\label{S2E1}`–`\label{S2E2}`) -/

section FourierGaussianInit

/-- Off-diagonal vanishing of the Fourier Gaussian initial correlations. -/
theorem corrFourier_gaussianInitCorr_ne (N₀ : Vec3 → ℝ) {L M : ℕ} (h : L ≠ M)
    (k : Fin L → Vec3) (ξ : Fin M → Vec3) :
    corrFourier (gaussianInitCorr N₀ L M) k ξ = 0 := by simp [h]

/-- Two-variable Gaussian shift identity:
`∫ dx exp(-i (⟪k, x⟫ - ⟪ξ, y⟫)) N₀(x - y) = (2π)^{3/2} exp(-i ⟪k - ξ, y⟫) n₀(k)`. -/
theorem integral_exp_gaussianShift_eq_bochnerFourier (N₀ : Vec3 → ℝ) (k ξ y : Vec3) :
    (∫ x : Vec3,
        Complex.exp (-Complex.I * ((inner ℝ k x - inner ℝ ξ y : ℝ) : ℂ)) * (N₀ (x - y) : ℂ)) =
      ((2 * Real.pi) ^ ((3 : ℝ) / 2) : ℝ) •
        (Complex.exp (-Complex.I * (inner ℝ (k - ξ) y : ℂ)) *
          MeasureTheory.bochnerFourier (fun z ↦ (N₀ z : ℂ)) k) := by
  have hshift : (∫ x : Vec3,
        Complex.exp (-Complex.I * ((inner ℝ k x - inner ℝ ξ y : ℝ) : ℂ)) * (N₀ (x - y) : ℂ)) =
      ∫ z : Vec3,
        Complex.exp (-Complex.I * ((inner ℝ k (z + y) - inner ℝ ξ y : ℝ) : ℂ)) * (N₀ z : ℂ) := by
    rw [← MeasureTheory.integral_add_right_eq_self
      (fun x : Vec3 ↦ Complex.exp (-Complex.I * ((inner ℝ k x - inner ℝ ξ y : ℝ) : ℂ)) *
        (N₀ (x - y) : ℂ)) y]
    exact integral_congr_ae (.of_forall fun z ↦ by dsimp only; rw [add_sub_cancel_right])
  have hsub : (∫ z : Vec3,
        Complex.exp (-Complex.I * ((inner ℝ k (z + y) - inner ℝ ξ y : ℝ) : ℂ)) * (N₀ z : ℂ)) =
      Complex.exp (-Complex.I * (inner ℝ (k - ξ) y : ℂ)) *
        ∫ z : Vec3, Complex.exp (-(⟪z, k⟫_ℝ : ℂ) * Complex.I) * (N₀ z : ℂ) := by
    rw [← integral_const_mul]
    refine integral_congr_ae (.of_forall fun z ↦ ?_)
    dsimp only; rw [← mul_assoc, ← Complex.exp_add]; congr 2
    rw [inner_add_right, inner_sub_left, real_inner_comm z k]; push_cast; ring
  rw [hshift, hsub, bochnerFourier_vec3_eq, Complex.real_smul, ← one_mul (_ * ∫ z, _),
    ← two_pi_rpow_half_mul_neg]; ring

private lemma integrable_gaussianShift_pair {N₀ : Vec3 → ℝ} (hN₀ : Integrable N₀)
    (φ ψ : SchwartzMap Vec3 ℂ) :
    Integrable (fun q : Vec3 × Vec3 ↦
      (N₀ q.2 : ℂ) * (MeasureTheory.bochnerFourier (φ : Vec3 → ℂ) (q.2 + q.1) *
        MeasureTheory.bochnerFourierInv (ψ : Vec3 → ℂ) q.1)) := by
  have hN₀C : Integrable (fun z : Vec3 ↦ (N₀ z : ℂ)) := Complex.ofRealCLM.integrable_comp hN₀
  obtain ⟨Cφ, _, hCφ⟩ := exists_bound_bochnerFourier_schwartz φ
  have hFψ := integrable_bochnerFourierInv_schwartz ψ
  refine ((hFψ.norm.const_mul Cφ).mul_prod hN₀C.norm).mono'
    (hN₀C.aestronglyMeasurable.comp_snd.mul
      ((((continuous_bochnerFourier_schwartz φ).comp
          (continuous_snd.add continuous_fst)).aestronglyMeasurable).mul
        hFψ.aestronglyMeasurable.comp_fst))
    (.of_forall fun q ↦ ?_)
  rw [norm_mul, norm_mul]
  calc
    _ ≤ ‖(N₀ q.2 : ℂ)‖ * (Cφ * ‖MeasureTheory.bochnerFourierInv (ψ : Vec3 → ℂ) q.1‖) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hCφ _) (norm_nonneg _))
          (norm_nonneg _)
    _ = _ := by ring

private lemma pair_one_gaussianShift_schwartz {N₀ : Vec3 → ℝ} (hN₀ : Integrable N₀)
    (φ ψ : SchwartzMap Vec3 ℂ) :
    (∫ y : Vec3, ∫ x : Vec3, (N₀ (x - y) : ℂ) *
        (MeasureTheory.bochnerFourier (φ : Vec3 → ℂ) x *
          MeasureTheory.bochnerFourierInv (ψ : Vec3 → ℂ) y)) =
      ((2 * Real.pi) ^ ((3 : ℝ) / 2) : ℝ) •
        ∫ k : Vec3, MeasureTheory.bochnerFourier (fun z ↦ (N₀ z : ℂ)) k * φ k * ψ k := by
  have hN₀C : Integrable (fun z : Vec3 ↦ (N₀ z : ℂ)) := Complex.ofRealCLM.integrable_comp hN₀
  have hshift : ∀ y : Vec3,
      (∫ x : Vec3, (N₀ (x - y) : ℂ) * (MeasureTheory.bochnerFourier (φ : Vec3 → ℂ) x *
          MeasureTheory.bochnerFourierInv (ψ : Vec3 → ℂ) y)) =
        ∫ z : Vec3, (N₀ z : ℂ) * (MeasureTheory.bochnerFourier (φ : Vec3 → ℂ) (z + y) *
          MeasureTheory.bochnerFourierInv (ψ : Vec3 → ℂ) y) := fun y ↦ by
    rw [← MeasureTheory.integral_add_right_eq_self
      (fun x : Vec3 ↦ (N₀ (x - y) : ℂ) * (MeasureTheory.bochnerFourier (φ : Vec3 → ℂ) x *
        MeasureTheory.bochnerFourierInv (ψ : Vec3 → ℂ) y)) y]
    exact integral_congr_ae (.of_forall fun z ↦ by dsimp only; rw [add_sub_cancel_right])
  simp_rw [hshift]
  rw [integral_integral_swap (integrable_gaussianShift_pair hN₀ φ ψ)]
  have hy_conv : ∀ z : Vec3,
      (∫ y : Vec3, (N₀ z : ℂ) * (MeasureTheory.bochnerFourier (φ : Vec3 → ℂ) (z + y) *
          MeasureTheory.bochnerFourierInv (ψ : Vec3 → ℂ) y)) =
        ∫ k : Vec3, Complex.exp (-(⟪z, k⟫_ℝ : ℂ) * Complex.I) * (N₀ z : ℂ) * (φ k * ψ k) := by
    intro z
    rw [integral_const_mul, integral_bochnerFourier_add_mul_inv φ ψ z, ← integral_const_mul]
    exact integral_congr_ae (.of_forall fun k ↦ by dsimp only; ring)
  simp_rw [hy_conv]
  let φψ : SchwartzMap Vec3 ℂ := SchwartzMap.pairing (ContinuousLinearMap.mul ℂ ℂ) φ ψ
  have hjoint_zk : Integrable (fun q : Vec3 × Vec3 ↦
      Complex.exp (-(⟪q.1, q.2⟫_ℝ : ℂ) * Complex.I) * (N₀ q.1 : ℂ) * (φ q.2 * ψ q.2)) :=
    (hN₀C.norm.mul_prod φψ.integrable.norm).mono'
      (((Continuous.aestronglyMeasurable (by fun_prop)).mul
          hN₀C.aestronglyMeasurable.comp_fst).mul φψ.integrable.aestronglyMeasurable.comp_snd)
      (.of_forall fun q ↦ by
        dsimp only [φψ, SchwartzMap.pairing_apply_apply, ContinuousLinearMap.mul_apply']
        rw [norm_mul, norm_mul, norm_cexp_neg_real_mul_I, one_mul])
  rw [integral_integral_swap hjoint_zk]
  have hk_final : ∀ k : Vec3,
      (∫ z : Vec3, Complex.exp (-(⟪z, k⟫_ℝ : ℂ) * Complex.I) * (N₀ z : ℂ) * (φ k * ψ k)) =
        (((2 * Real.pi) ^ ((3 : ℝ) / 2) : ℝ) : ℂ) *
          (MeasureTheory.bochnerFourier (fun z ↦ (N₀ z : ℂ)) k * φ k * ψ k) := fun k ↦ by
    rw [integral_mul_const, bochnerFourier_vec3_eq, ← one_mul ((∫ z, _) * _),
      ← two_pi_rpow_half_mul_neg]; ring
  simp_rw [hk_final]; rw [integral_const_mul, Complex.real_smul]

/-- Distributional Fourier Gaussian pairing:
pairing `corrFourier (gaussianInitCorrDiag N₀ L)` against `φ ⊗ ψ` equals
`(2π)^{3L/2} ∑_{σ ∈ S_L} ∏_{j=1}^L ∫ dk n₀(k) φ_j(k) ψ_{σ(j)}(k)` without Dirac axioms. -/
theorem corrFourierSchwartzPairing_gaussianInitCorrDiag {N₀ : Vec3 → ℝ} (hN₀ : Integrable N₀)
    (L : ℕ) (φ ψ : Fin L → SchwartzMap Vec3 ℂ) :
    corrFourierSchwartzPairing (gaussianInitCorrDiag N₀ L) φ ψ =
      ((2 * Real.pi) ^ ((3 : ℝ) * (L : ℝ) / 2) : ℝ) •
        ∑ σ : Equiv.Perm (Fin L), ∏ j : Fin L,
          ∫ k : Vec3,
            MeasureTheory.bochnerFourier (fun z ↦ (N₀ z : ℂ)) k * φ j k * ψ (σ j) k := by
  have hpi : (0 : ℝ) < 2 * Real.pi := by positivity
  have hN₀C : Integrable (fun z : Vec3 ↦ (N₀ z : ℂ)) := Complex.ofRealCLM.integrable_comp hN₀
  rw [corrFourierSchwartzPairing_def]
  simp_rw [fun x y ↦ corrFourier_mul_prod (fun j ↦ (φ j : Vec3 → ℂ)) (fun ℓ ↦ (ψ ℓ : Vec3 → ℂ)) x y,
    gaussianInitCorrDiag_def, Finset.sum_mul]
  let gPair (j : Fin L) (σ : Equiv.Perm (Fin L)) (w : Vec3) : ℂ :=
    ∫ xj : Vec3, (N₀ (xj - w) : ℂ) *
      (MeasureTheory.bochnerFourier (φ j : Vec3 → ℂ) xj *
        MeasureTheory.bochnerFourierInv (ψ (σ j) : Vec3 → ℂ) w)
  have hgPair_int : ∀ (σ : Equiv.Perm (Fin L)) (j : Fin L), Integrable (gPair j σ) := fun σ j ↦ by
    refine (integrable_gaussianShift_pair hN₀ (φ j) (ψ (σ j))).integral_prod_left.congr
      (.of_forall fun w ↦ ?_)
    dsimp only [gPair]
    rw [← MeasureTheory.integral_add_right_eq_self
      (fun xj : Vec3 ↦ (N₀ (xj - w) : ℂ) *
        (MeasureTheory.bochnerFourier (φ j : Vec3 → ℂ) xj *
          MeasureTheory.bochnerFourierInv (ψ (σ j) : Vec3 → ℂ) w)) w]
    exact integral_congr_ae (.of_forall fun z ↦ by dsimp only; rw [add_sub_cancel_right])
  have hterm_int_x : ∀ (σ : Equiv.Perm (Fin L)) (y : Fin L → Vec3),
      Integrable (fun x : Fin L → Vec3 ↦
        (∏ j, (N₀ (x j - y (σ j)) : ℂ)) *
          ((∏ j, MeasureTheory.bochnerFourier (φ j : Vec3 → ℂ) (x j)) *
            (∏ ℓ, MeasureTheory.bochnerFourierInv (ψ ℓ : Vec3 → ℂ) (y ℓ)))) := by
    intro σ y
    rw [show (fun x : Fin L → Vec3 ↦ (∏ j, (N₀ (x j - y (σ j)) : ℂ)) *
          ((∏ j, MeasureTheory.bochnerFourier (φ j : Vec3 → ℂ) (x j)) *
            (∏ ℓ, MeasureTheory.bochnerFourierInv (ψ ℓ : Vec3 → ℂ) (y ℓ)))) =
        fun x ↦ (∏ ℓ, MeasureTheory.bochnerFourierInv (ψ ℓ : Vec3 → ℂ) (y ℓ)) *
          ∏ j, ((N₀ (x j - y (σ j)) : ℂ) * MeasureTheory.bochnerFourier (φ j : Vec3 → ℂ) (x j))
        from funext fun _ ↦ by rw [Finset.prod_mul_distrib]; ring]
    refine (integrable_fin_vec3_prod (f := fun j u ↦ (N₀ (u - y (σ j)) : ℂ) *
        MeasureTheory.bochnerFourier (φ j : Vec3 → ℂ) u) fun j ↦ ?_).const_mul _
    obtain ⟨Cj, _, hCj⟩ := exists_bound_bochnerFourier_schwartz (φ j)
    have hNshift := hN₀C.comp_sub_right (y (σ j))
    exact (hNshift.norm.const_mul Cj).mono'
      (hNshift.aestronglyMeasurable.mul
        (continuous_bochnerFourier_schwartz (φ j)).aestronglyMeasurable)
      (.of_forall fun u ↦ by
        rw [norm_mul, mul_comm Cj]; exact mul_le_mul_of_nonneg_left (hCj u) (norm_nonneg _))
  have hinner_sum : ∀ y : Fin L → Vec3,
      (∫ x : Fin L → Vec3, ∑ σ : Equiv.Perm (Fin L),
          (∏ j, (N₀ (x j - y (σ j)) : ℂ)) *
            ((∏ j, MeasureTheory.bochnerFourier (φ j : Vec3 → ℂ) (x j)) *
              (∏ ℓ, MeasureTheory.bochnerFourierInv (ψ ℓ : Vec3 → ℂ) (y ℓ)))) =
        ∑ σ : Equiv.Perm (Fin L), ∏ j : Fin L, gPair j σ (y (σ j)) := by
    intro y
    rw [integral_finsetSum Finset.univ fun σ _ ↦ hterm_int_x σ y]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    have hreidx := (Equiv.prod_comp σ
      fun ℓ ↦ MeasureTheory.bochnerFourierInv (ψ ℓ : Vec3 → ℂ) (y ℓ)).symm
    have hpx : (fun x : Fin L → Vec3 ↦ (∏ j, (N₀ (x j - y (σ j)) : ℂ)) *
          ((∏ j, MeasureTheory.bochnerFourier (φ j : Vec3 → ℂ) (x j)) *
            (∏ ℓ, MeasureTheory.bochnerFourierInv (ψ ℓ : Vec3 → ℂ) (y ℓ)))) =
        fun x ↦ ∏ j, ((N₀ (x j - y (σ j)) : ℂ) *
          (MeasureTheory.bochnerFourier (φ j : Vec3 → ℂ) (x j) *
            MeasureTheory.bochnerFourierInv (ψ (σ j) : Vec3 → ℂ) (y (σ j)))) := by
      ext x; rw [hreidx, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    rw [hpx]
    exact MeasureTheory.integral_fin_nat_prod_volume_eq_prod (fun j xj ↦
      (N₀ (xj - y (σ j)) : ℂ) *
        (MeasureTheory.bochnerFourier (φ j : Vec3 → ℂ) xj *
          MeasureTheory.bochnerFourierInv (ψ (σ j) : Vec3 → ℂ) (y (σ j))))
  simp_rw [hinner_sum]
  have houter_int : ∀ σ : Equiv.Perm (Fin L),
      Integrable (fun y : Fin L → Vec3 ↦ ∏ j : Fin L, gPair j σ (y (σ j))) := fun σ ↦ by
    let e := MeasurableEquiv.piCongrLeft (fun _ : Fin L ↦ Vec3) σ
    have hmp := MeasureTheory.volume_measurePreserving_piCongrLeft (fun _ : Fin L ↦ Vec3) σ
    have hrew : (fun y : Fin L → Vec3 ↦ ∏ j : Fin L, gPair j σ (y (σ j))) =
        (fun w : Fin L → Vec3 ↦ ∏ j : Fin L, gPair j σ (w j)) ∘ e.symm := by
      ext y; exact Finset.prod_congr rfl fun j _ ↦ by
        simp [e, MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft]
    rw [hrew]
    exact hmp.symm.integrable_comp_of_integrable (integrable_fin_vec3_prod (hgPair_int σ))
  rw [integral_finsetSum Finset.univ fun σ _ ↦ houter_int σ, Complex.real_smul,
    show (((2 * Real.pi) ^ ((3 : ℝ) * (L : ℝ) / 2) : ℝ) : ℂ) =
      (((2 * Real.pi) ^ ((3 : ℝ) / 2) : ℝ) : ℂ) ^ L by
        rw [← Complex.ofReal_pow, ← Real.rpow_natCast _ L, ← Real.rpow_mul hpi.le]; congr 2; ring,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  let e := MeasurableEquiv.piCongrLeft (fun _ : Fin L ↦ Vec3) σ
  have hmp := MeasureTheory.volume_measurePreserving_piCongrLeft (fun _ : Fin L ↦ Vec3) σ
  rw [← hmp.integral_comp',
    show (fun y : Fin L → Vec3 ↦ ∏ j : Fin L, gPair j σ (e y (σ j))) =
      fun y ↦ ∏ j : Fin L, gPair j σ (y j) from funext fun y ↦
        Finset.prod_congr rfl fun j _ ↦ by simp [e, MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft],
    MeasureTheory.integral_fin_nat_prod_volume_eq_prod (fun j ↦ gPair j σ)]
  simp_rw [gPair, pair_one_gaussianShift_schwartz hN₀, Complex.real_smul, Finset.prod_mul_distrib,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- Off-diagonal vanishing of the tempered Schwartz pairing for `gaussianInitCorr`. -/
theorem corrFourierSchwartzPairing_gaussianInitCorr_ne (N₀ : Vec3 → ℝ) {L M : ℕ} (h : L ≠ M)
    (φ : Fin L → SchwartzMap Vec3 ℂ) (ψ : Fin M → SchwartzMap Vec3 ℂ) :
    corrFourierSchwartzPairing (gaussianInitCorr N₀ L M) φ ψ = 0 := by simp [h]

end FourierGaussianInit

/-! ### Reduced translation-invariant `(2, 2)` Fourier form -/

section ReducedCorrTwoFourier

/-- Fourier transform of the reduced translation-invariant `(2, 2)` correlation
`F_{2,2}^{(τ)}(x_1, x_2; y_1) = F_{2,2}(x_1, x_2; y_1, 0)`. -/
noncomputable def reducedCorrTwoFourier
    (F₂₂ : (Fin 2 → Vec3) → (Fin 2 → Vec3) → ℂ) (k₁ k₂ ξ₁ : Vec3) : ℂ :=
  ((2 * Real.pi) ^ (-(9 : ℝ) / 2) : ℝ) • ∫ x₁ : Vec3, ∫ x₂ : Vec3, ∫ y₁ : Vec3,
    Complex.exp (-Complex.I * ((inner ℝ k₁ x₁ + inner ℝ k₂ x₂ - inner ℝ ξ₁ y₁ : ℝ) : ℂ)) *
      reducedCorrTwo F₂₂ x₁ x₂ y₁

/-- Unfolding lemma for `reducedCorrTwoFourier`. -/
theorem reducedCorrTwoFourier_def
    (F₂₂ : (Fin 2 → Vec3) → (Fin 2 → Vec3) → ℂ) (k₁ k₂ ξ₁ : Vec3) :
    reducedCorrTwoFourier F₂₂ k₁ k₂ ξ₁ =
      ((2 * Real.pi) ^ (-(9 : ℝ) / 2) : ℝ) • ∫ x₁ : Vec3, ∫ x₂ : Vec3, ∫ y₁ : Vec3,
        Complex.exp (-Complex.I * ((inner ℝ k₁ x₁ + inner ℝ k₂ x₂ - inner ℝ ξ₁ y₁ : ℝ) : ℂ)) *
          reducedCorrTwo F₂₂ x₁ x₂ y₁ := by rw [reducedCorrTwoFourier]

/-- Evaluation formula for `reducedCorrTwoFourier`. -/
@[simp, grind =]
theorem reducedCorrTwoFourier_apply
    (F₂₂ : (Fin 2 → Vec3) → (Fin 2 → Vec3) → ℂ) (k₁ k₂ ξ₁ : Vec3) :
    reducedCorrTwoFourier F₂₂ k₁ k₂ ξ₁ =
      ((2 * Real.pi) ^ (-(9 : ℝ) / 2) : ℝ) • ∫ x₁ : Vec3, ∫ x₂ : Vec3, ∫ y₁ : Vec3,
        Complex.exp (-Complex.I * ((inner ℝ k₁ x₁ + inner ℝ k₂ x₂ - inner ℝ ξ₁ y₁ : ℝ) : ℂ)) *
          reducedCorrTwo F₂₂ x₁ x₂ y₁ := by rw [reducedCorrTwoFourier]

private def vec3ShearEquiv :
    (Vec3 × (Vec3 × Vec3 × Vec3)) ≃ᵐ ((Vec3 × Vec3) × (Vec3 × Vec3)) where
  toFun w := ((w.2.2.2 + w.1, w.1), (w.2.1 + w.1, w.2.2.1 + w.1))
  invFun z := (z.1.2, (z.2.1 - z.1.2, z.2.2 - z.1.2, z.1.1 - z.1.2))
  left_inv := fun ⟨_, _, _, _⟩ ↦ by simp
  right_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ ↦ by simp
  measurable_toFun :=
    (by fun_prop : Continuous fun w : Vec3 × Vec3 × Vec3 × Vec3 ↦
      ((w.2.2.2 + w.1, w.1), (w.2.1 + w.1, w.2.2.1 + w.1))).measurable
  measurable_invFun :=
    (by fun_prop : Continuous fun z : (Vec3 × Vec3) × Vec3 × Vec3 ↦
      (z.1.2, (z.2.1 - z.1.2, z.2.2 - z.1.2, z.1.1 - z.1.2))).measurable

private lemma measurePreserving_vec3ShearEquiv :
    MeasurePreserving vec3ShearEquiv ((volume : Measure Vec3).prod μVec3Prod3)
      (((volume : Measure Vec3).prod (volume : Measure Vec3)).prod
        ((volume : Measure Vec3).prod (volume : Measure Vec3))) := by
  refine ⟨vec3ShearEquiv.measurable, Measure.ext_of_lintegral _ fun g hg ↦ ?_⟩
  rw [lintegral_map hg vec3ShearEquiv.measurable,
    MeasureTheory.lintegral_prod (fun w ↦ g (vec3ShearEquiv w))
      (hg.comp vec3ShearEquiv.measurable).aemeasurable,
    MeasureTheory.lintegral_prod g hg.aemeasurable]
  have hinner : ∀ y₂ : Vec3,
      (∫⁻ p : Vec3 × Vec3 × Vec3, g (vec3ShearEquiv (y₂, p)) ∂μVec3Prod3) =
        ∫⁻ y₁ : Vec3, ∫⁻ x : Vec3 × Vec3, g ((y₁, y₂), x)
          ∂((volume : Measure Vec3).prod (volume : Measure Vec3)) := by
    intro y₂
    rw [MeasureTheory.lintegral_prod _ (by fun_prop)]
    have h1 : ∀ x₁ : Vec3,
        (∫⁻ r : Vec3 × Vec3, g ((r.2 + y₂, y₂), (x₁ + y₂, r.1 + y₂))
            ∂((volume : Measure Vec3).prod (volume : Measure Vec3))) =
          ∫⁻ y₁ : Vec3, ∫⁻ x₂ : Vec3, g ((y₁, y₂), (x₁ + y₂, x₂)) := fun x₁ ↦ by
      rw [MeasureTheory.lintegral_prod_symm _ (by fun_prop),
        ← MeasureTheory.lintegral_add_right_eq_self
          (fun y₁ : Vec3 ↦ ∫⁻ x₂ : Vec3, g ((y₁, y₂), (x₁ + y₂, x₂))) y₂]
      exact lintegral_congr fun y₁ ↦ MeasureTheory.lintegral_add_right_eq_self
        (fun x₂ : Vec3 ↦ g ((y₁ + y₂, y₂), (x₁ + y₂, x₂))) y₂
    have hstep : (fun x₁ : Vec3 ↦ ∫⁻ r : Vec3 × Vec3,
          g (vec3ShearEquiv (y₂, (x₁, r)))
            ∂((volume : Measure Vec3).prod (volume : Measure Vec3))) =
        fun x₁ ↦ ∫⁻ y₁ : Vec3, ∫⁻ x₂ : Vec3, g ((y₁, y₂), (x₁ + y₂, x₂)) := funext h1
    rw [hstep, MeasureTheory.lintegral_lintegral_swap (by fun_prop)]
    refine lintegral_congr fun y₁ ↦ ?_
    rw [MeasureTheory.lintegral_prod _ (by fun_prop)]
    exact MeasureTheory.lintegral_add_right_eq_self
      (fun x₁ : Vec3 ↦ ∫⁻ x₂ : Vec3, g ((y₁, y₂), (x₁, x₂))) y₂
  simp_rw [hinner]; rw [MeasureTheory.lintegral_prod_symm _ (by fun_prop)]

private lemma reducedCorrTwo_fourier_kernel_eval (φ₁ φ₂ ψ₁ ψ₂ : SchwartzMap Vec3 ℂ)
    (x₁ x₂ y₁ : Vec3) :
    (∫ y₂ : Vec3,
        (MeasureTheory.bochnerFourier (φ₁ : Vec3 → ℂ) (x₁ + y₂) *
          MeasureTheory.bochnerFourier (φ₂ : Vec3 → ℂ) (x₂ + y₂)) *
         (MeasureTheory.bochnerFourierInv (ψ₁ : Vec3 → ℂ) (y₁ + y₂) *
          MeasureTheory.bochnerFourierInv (ψ₂ : Vec3 → ℂ) y₂)) =
      (((2 * Real.pi) ^ (-(3 : ℝ)) : ℝ) : ℂ) *
        ∫ k₁ : Vec3, ∫ k₂ : Vec3, ∫ ξ₁ : Vec3,
          Complex.exp (-Complex.I *
            ((inner ℝ k₁ x₁ + inner ℝ k₂ x₂ - inner ℝ ξ₁ y₁ : ℝ) : ℂ)) *
            (φ₁ k₁ * φ₂ k₂ * ψ₁ ξ₁ * ψ₂ (k₁ + k₂ - ξ₁)) := by
  have h23 : Integrable (fun r : Vec3 × Vec3 ↦ φ₂ r.1 * ψ₁ r.2)
      ((volume : Measure Vec3).prod (volume : Measure Vec3)) :=
    φ₂.integrable.mul_prod ψ₁.integrable
  have hΦ : Integrable (fun q : Vec3 × Vec3 × Vec3 ↦ φ₁ q.1 * φ₂ q.2.1 * ψ₁ q.2.2) μVec3Prod3 :=
    (φ₁.integrable.mul_prod h23).congr (.of_forall fun _ ↦ by ring)
  have hFψ₂ := integrable_bochnerFourierInv_schwartz ψ₂
  let r3 : ℂ := (((2 * Real.pi) ^ (-(9 : ℝ) / 2) : ℝ) : ℂ)
  have hr3 : (((2 * Real.pi) ^ (-(3 : ℝ) / 2) : ℝ) : ℂ) *
      (((2 * Real.pi) ^ (-(3 : ℝ) / 2) : ℝ) : ℂ) *
      (((2 * Real.pi) ^ (-(3 : ℝ) / 2) : ℝ) : ℂ) = r3 := by
    dsimp only [r3]; rw [two_pi_rpow_mul, two_pi_rpow_mul]; congr 2; norm_num
  let θ (y₂ : Vec3) (q : Vec3 × Vec3 × Vec3) : ℝ :=
    inner ℝ q.1 (x₁ + y₂) + inner ℝ q.2.1 (x₂ + y₂) - inner ℝ q.2.2 (y₁ + y₂)
  have hinner : ∀ y₂ : Vec3,
      (MeasureTheory.bochnerFourier (φ₁ : Vec3 → ℂ) (x₁ + y₂) *
        MeasureTheory.bochnerFourier (φ₂ : Vec3 → ℂ) (x₂ + y₂)) *
       (MeasureTheory.bochnerFourierInv (ψ₁ : Vec3 → ℂ) (y₁ + y₂) *
        MeasureTheory.bochnerFourierInv (ψ₂ : Vec3 → ℂ) y₂) =
      r3 * ∫ q : Vec3 × Vec3 × Vec3, Complex.exp (-Complex.I * (θ y₂ q : ℂ)) *
        (φ₁ q.1 * φ₂ q.2.1 * ψ₁ q.2.2) * MeasureTheory.bochnerFourierInv (ψ₂ : Vec3 → ℂ) y₂
        ∂μVec3Prod3 := by
    intro y₂
    rw [integral_mul_const,
      integral_vec3Prod3_eq_iter (integrable_phase_mul (by dsimp only [θ]; fun_prop) hΦ)]
    have hfact : ∀ k₁ k₂ ξ₁ : Vec3,
        Complex.exp (-Complex.I * (θ y₂ (k₁, k₂, ξ₁) : ℂ)) * (φ₁ k₁ * φ₂ k₂ * ψ₁ ξ₁) =
          (Complex.exp (-(⟪k₁, x₁ + y₂⟫_ℝ : ℂ) * Complex.I) * φ₁ k₁) *
            ((Complex.exp (-(⟪k₂, x₂ + y₂⟫_ℝ : ℂ) * Complex.I) * φ₂ k₂) *
             (Complex.exp ((⟪ξ₁, y₁ + y₂⟫_ℝ : ℂ) * Complex.I) * ψ₁ ξ₁)) := fun k₁ k₂ ξ₁ ↦ by
      rw [show Complex.exp (-Complex.I * (θ y₂ (k₁, k₂, ξ₁) : ℂ)) =
        Complex.exp (-(⟪k₁, x₁ + y₂⟫_ℝ : ℂ) * Complex.I) *
          Complex.exp (-(⟪k₂, x₂ + y₂⟫_ℝ : ℂ) * Complex.I) *
          Complex.exp ((⟪ξ₁, y₁ + y₂⟫_ℝ : ℂ) * Complex.I) by
            dsimp only [θ]; rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; push_cast; ring]
      ring
    simp_rw [hfact, integral_const_mul, integral_mul_const]
    rw [bochnerFourier_vec3_eq, bochnerFourier_vec3_eq, bochnerFourierInv_vec3_eq, ← hr3]; ring
  simp_rw [hinner, integral_const_mul]
  have hjoint : Integrable (fun w : Vec3 × (Vec3 × Vec3 × Vec3) ↦
      Complex.exp (-Complex.I * (θ w.1 w.2 : ℂ)) * (φ₁ w.2.1 * φ₂ w.2.2.1 * ψ₁ w.2.2.2) *
        MeasureTheory.bochnerFourierInv (ψ₂ : Vec3 → ℂ) w.1)
      ((volume : Measure Vec3).prod μVec3Prod3) :=
    (hFψ₂.norm.mul_prod hΦ.norm).mono'
      (((Continuous.aestronglyMeasurable (by dsimp only [θ]; fun_prop)).mul
          hΦ.aestronglyMeasurable.comp_snd).mul hFψ₂.aestronglyMeasurable.comp_fst)
      (.of_forall fun w ↦ by rw [norm_mul, norm_mul, norm_cexp_neg_I_mul_real, one_mul, mul_comm])
  rw [integral_integral_swap hjoint]
  have hq_ev : ∀ q : Vec3 × Vec3 × Vec3,
      (∫ y₂ : Vec3, Complex.exp (-Complex.I * (θ y₂ q : ℂ)) *
          (φ₁ q.1 * φ₂ q.2.1 * ψ₁ q.2.2) * MeasureTheory.bochnerFourierInv (ψ₂ : Vec3 → ℂ) y₂) =
        (((2 * Real.pi) ^ ((3 : ℝ) / 2) : ℝ) : ℂ) *
          (Complex.exp (-Complex.I * (θ 0 q : ℂ)) *
            (φ₁ q.1 * φ₂ q.2.1 * ψ₁ q.2.2 * ψ₂ (q.1 + q.2.1 - q.2.2))) := by
    intro q
    have hs : (fun y₂ : Vec3 ↦ Complex.exp (-Complex.I * (θ y₂ q : ℂ)) *
          (φ₁ q.1 * φ₂ q.2.1 * ψ₁ q.2.2) * MeasureTheory.bochnerFourierInv (ψ₂ : Vec3 → ℂ) y₂) =
        fun y₂ ↦ (Complex.exp (-Complex.I * (θ 0 q : ℂ)) * (φ₁ q.1 * φ₂ q.2.1 * ψ₁ q.2.2)) *
          (Complex.exp (-(⟪q.1 + q.2.1 - q.2.2, y₂⟫_ℝ : ℂ) * Complex.I) *
            MeasureTheory.bochnerFourierInv (ψ₂ : Vec3 → ℂ) y₂) := by
      ext y₂
      have hexp : Complex.exp (-Complex.I * (θ y₂ q : ℂ)) =
          Complex.exp (-Complex.I * (θ 0 q : ℂ)) *
            Complex.exp (-(⟪q.1 + q.2.1 - q.2.2, y₂⟫_ℝ : ℂ) * Complex.I) := by
        dsimp only [θ]; rw [← Complex.exp_add]; congr 1
        simp only [add_zero, inner_add_right, inner_sub_left, inner_add_left]; push_cast; ring
      rw [hexp]; ring
    rw [hs, integral_const_mul, integral_exp_neg_bochnerFourierInv_schwartz ψ₂]; ring
  simp_rw [hq_ev]
  rw [integral_const_mul, ← mul_assoc,
    show r3 * (((2 * Real.pi) ^ ((3 : ℝ) / 2) : ℝ) : ℂ) =
      (((2 * Real.pi) ^ (-(3 : ℝ)) : ℝ) : ℂ) by
        dsimp only [r3]; rw [two_pi_rpow_mul]; congr 2; norm_num]
  congr 1
  simp only [θ, add_zero]
  exact integral_vec3Prod3_eq_iter (integrable_phase_mul
    (θ := fun q : Vec3 × Vec3 × Vec3 ↦ inner ℝ q.1 x₁ + inner ℝ q.2.1 x₂ - inner ℝ q.2.2 y₁)
    (by fun_prop) (integrable_schwartz_four_momentum φ₁ φ₂ ψ₁ ψ₂))

private lemma corrFourierSchwartzPairing_eq_shear_integral
    {F₂₂ : (Fin 2 → Vec3) → (Fin 2 → Vec3) → ℂ}
    (htrans : ∀ (x y : Fin 2 → Vec3) (a : Vec3),
      F₂₂ (fun j ↦ x j + a) (fun ℓ ↦ y ℓ + a) = F₂₂ x y)
    (hred : Integrable (fun p : Vec3 × Vec3 × Vec3 ↦ reducedCorrTwo F₂₂ p.1 p.2.1 p.2.2))
    (φ₁ φ₂ ψ₁ ψ₂ : SchwartzMap Vec3 ℂ) :
    let H : Vec3 → (Vec3 × Vec3 × Vec3) → ℂ := fun y₂ p ↦
      reducedCorrTwo F₂₂ p.1 p.2.1 p.2.2 *
        ((MeasureTheory.bochnerFourier (φ₁ : Vec3 → ℂ) (p.1 + y₂) *
          MeasureTheory.bochnerFourier (φ₂ : Vec3 → ℂ) (p.2.1 + y₂)) *
         (MeasureTheory.bochnerFourierInv (ψ₁ : Vec3 → ℂ) (p.2.2 + y₂) *
          MeasureTheory.bochnerFourierInv (ψ₂ : Vec3 → ℂ) y₂))
    Integrable (Function.uncurry H) ((volume : Measure Vec3).prod μVec3Prod3) ∧
      corrFourierSchwartzPairing F₂₂ ![φ₁, φ₂] ![ψ₁, ψ₂] =
        ∫ y₂ : Vec3, ∫ p : Vec3 × Vec3 × Vec3, H y₂ p ∂μVec3Prod3 := by
  intro H
  have hred_μ : Integrable (fun p : Vec3 × Vec3 × Vec3 ↦ reducedCorrTwo F₂₂ p.1 p.2.1 p.2.2)
      μVec3Prod3 := hred
  obtain ⟨C₁, hC₁0, hC₁⟩ := exists_bound_bochnerFourier_schwartz φ₁
  obtain ⟨C₂, hC₂0, hC₂⟩ := exists_bound_bochnerFourier_schwartz φ₂
  obtain ⟨D₁, _, hD₁⟩ := exists_bound_bochnerFourierInv_schwartz ψ₁
  have hFψ₂ := integrable_bochnerFourierInv_schwartz ψ₂
  have hH_int : Integrable (Function.uncurry H) ((volume : Measure Vec3).prod μVec3Prod3) := by
    refine ((hFψ₂.norm.const_mul (C₁ * C₂ * D₁)).mul_prod hred_μ.norm).mono' ?_
      (.of_forall fun q ↦ ?_)
    · have hcont : Continuous (fun q : Vec3 × (Vec3 × Vec3 × Vec3) ↦
          (MeasureTheory.bochnerFourier (φ₁ : Vec3 → ℂ) (q.2.1 + q.1) *
            MeasureTheory.bochnerFourier (φ₂ : Vec3 → ℂ) (q.2.2.1 + q.1)) *
           (MeasureTheory.bochnerFourierInv (ψ₁ : Vec3 → ℂ) (q.2.2.2 + q.1) *
            MeasureTheory.bochnerFourierInv (ψ₂ : Vec3 → ℂ) q.1)) :=
        (((continuous_bochnerFourier_schwartz φ₁).comp
            ((continuous_fst.comp continuous_snd).add continuous_fst)).mul
          ((continuous_bochnerFourier_schwartz φ₂).comp
            ((continuous_fst.comp (continuous_snd.comp continuous_snd)).add continuous_fst))).mul
        (((continuous_bochnerFourierInv_schwartz ψ₁).comp
            ((continuous_snd.comp (continuous_snd.comp continuous_snd)).add continuous_fst)).mul
          ((continuous_bochnerFourierInv_schwartz ψ₂).comp continuous_fst))
      exact hred_μ.aestronglyMeasurable.comp_snd.mul hcont.aestronglyMeasurable
    · dsimp only [Function.uncurry, H]; rw [norm_mul, norm_mul, norm_mul, norm_mul]
      have h1 : ‖MeasureTheory.bochnerFourier (φ₁ : Vec3 → ℂ) (q.2.1 + q.1)‖ *
          ‖MeasureTheory.bochnerFourier (φ₂ : Vec3 → ℂ) (q.2.2.1 + q.1)‖ *
          ‖MeasureTheory.bochnerFourierInv (ψ₁ : Vec3 → ℂ) (q.2.2.2 + q.1)‖ ≤ C₁ * C₂ * D₁ :=
        mul_le_mul
          (mul_le_mul (hC₁ (q.2.1 + q.1)) (hC₂ (q.2.2.1 + q.1)) (norm_nonneg _) hC₁0)
          (hD₁ (q.2.2.2 + q.1)) (norm_nonneg _) (mul_nonneg hC₁0 hC₂0)
      have h2 := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right h1
          (norm_nonneg (MeasureTheory.bochnerFourierInv (ψ₂ : Vec3 → ℂ) q.1)))
        (norm_nonneg (reducedCorrTwo F₂₂ q.2.1 q.2.2.1 q.2.2.2))
      linarith
  refine ⟨hH_int, ?_⟩
  let G : (Fin 2 → Vec3) → (Fin 2 → Vec3) → ℂ := fun x y ↦
    reducedCorrTwo F₂₂ (x 0 - y 1) (x 1 - y 1) (y 0 - y 1) *
      ((MeasureTheory.bochnerFourier (φ₁ : Vec3 → ℂ) (x 0) *
        MeasureTheory.bochnerFourier (φ₂ : Vec3 → ℂ) (x 1)) *
       (MeasureTheory.bochnerFourierInv (ψ₁ : Vec3 → ℂ) (y 0) *
        MeasureTheory.bochnerFourierInv (ψ₂ : Vec3 → ℂ) (y 1)))
  have hpair_G : corrFourierSchwartzPairing F₂₂ ![φ₁, φ₂] ![ψ₁, ψ₂] =
      ∫ y : Fin 2 → Vec3, ∫ x : Fin 2 → Vec3, G x y := by
    rw [corrFourierSchwartzPairing_def]
    refine integral_congr_ae (.of_forall fun y ↦ integral_congr_ae (.of_forall fun x ↦ ?_))
    dsimp only [G]
    rw [corrFourier_mul_prod (fun j ↦ (![φ₁, φ₂] j : Vec3 → ℂ))
      (fun ℓ ↦ (![ψ₁, ψ₂] ℓ : Vec3 → ℂ)) x y]
    have hx : x = ![x 0, x 1] := by ext i; fin_cases i <;> rfl
    have hy : y = ![y 0, y 1] := by ext i; fin_cases i <;> rfl
    rw [show F₂₂ x y = reducedCorrTwo F₂₂ (x 0 - y 1) (x 1 - y 1) (y 0 - y 1) by
      conv_lhs => rw [hx, hy]
      exact eq_reducedCorrTwo_of_translate_inv htrans (x 0) (x 1) (y 0) (y 1)]
    simp [Fin.prod_univ_two]
  let e2 := MeasurableEquiv.piFinTwo (fun _ : Fin 2 ↦ Vec3)
  have hmp22 : MeasurePreserving (e2.prodCongr e2)
      ((volume : Measure (Fin 2 → Vec3)).prod (volume : Measure (Fin 2 → Vec3)))
      (((volume : Measure Vec3).prod (volume : Measure Vec3)).prod
        ((volume : Measure Vec3).prod (volume : Measure Vec3))) :=
    (MeasureTheory.volume_preserving_piFinTwo (fun _ : Fin 2 ↦ Vec3)).prod
      (MeasureTheory.volume_preserving_piFinTwo (fun _ : Fin 2 ↦ Vec3))
  let f0 : ((Vec3 × Vec3) × (Vec3 × Vec3)) → ℂ := fun z ↦ G (e2.symm z.2) (e2.symm z.1)
  have hf0_comp : f0 ∘ vec3ShearEquiv = Function.uncurry H := by
    ext ⟨y₂, x₁, x₂, y₁⟩; simp [f0, G, H, vec3ShearEquiv, e2, MeasurableEquiv.piFinTwo]
  have hf0_int : Integrable f0 (((volume : Measure Vec3).prod (volume : Measure Vec3)).prod
      ((volume : Measure Vec3).prod (volume : Measure Vec3))) :=
    (measurePreserving_vec3ShearEquiv.integrable_comp_emb
      vec3ShearEquiv.measurableEmbedding).mp (hf0_comp.symm ▸ hH_int)
  have hG_int : Integrable (fun q : (Fin 2 → Vec3) × (Fin 2 → Vec3) ↦ G q.2 q.1)
      ((volume : Measure (Fin 2 → Vec3)).prod (volume : Measure (Fin 2 → Vec3))) :=
    (hmp22.integrable_comp_of_integrable hf0_int).congr
      (.of_forall fun q ↦ by simp [f0, MeasurableEquiv.prodCongr])
  rw [hpair_G, ← integral_prod _ hG_int,
    show (fun q : (Fin 2 → Vec3) × (Fin 2 → Vec3) ↦ G q.2 q.1) =
      fun q ↦ f0 ((e2.prodCongr e2) q) by ext q; simp [f0, MeasurableEquiv.prodCongr],
    hmp22.integral_comp' f0, ← measurePreserving_vec3ShearEquiv.integral_comp' f0,
    show (fun x ↦ f0 (vec3ShearEquiv x)) = Function.uncurry H from hf0_comp,
    integral_prod _ hH_int]
  rfl

/-- Reduced translation-invariant `(2, 2)` Fourier pairing:
if `F₂₂` is translation-invariant and `reducedCorrTwo F₂₂` is integrable on `Vec3 × Vec3 × Vec3`,
pairing `corrFourier F₂₂` against `φ₁ ⊗ φ₂ ⊗ ψ₁ ⊗ ψ₂` equals
`(2π)^{3/2} ∫ dk₁ dk₂ dξ₁ F̂_{2,2}^{(τ)}(k₁, k₂; ξ₁) φ₁(k₁) φ₂(k₂) ψ₁(ξ₁) ψ₂(k₁ + k₂ - ξ₁)`
without Dirac-measure axioms. -/
theorem corrFourierSchwartzPairing_reducedCorrTwo
    {F₂₂ : (Fin 2 → Vec3) → (Fin 2 → Vec3) → ℂ}
    (htrans : ∀ (x y : Fin 2 → Vec3) (a : Vec3),
      F₂₂ (fun j ↦ x j + a) (fun ℓ ↦ y ℓ + a) = F₂₂ x y)
    (hred : Integrable (fun p : Vec3 × Vec3 × Vec3 ↦ reducedCorrTwo F₂₂ p.1 p.2.1 p.2.2))
    (φ₁ φ₂ ψ₁ ψ₂ : SchwartzMap Vec3 ℂ) :
    corrFourierSchwartzPairing F₂₂ ![φ₁, φ₂] ![ψ₁, ψ₂] =
      ((2 * Real.pi) ^ ((3 : ℝ) / 2) : ℝ) •
        ∫ k₁ : Vec3, ∫ k₂ : Vec3, ∫ ξ₁ : Vec3,
          reducedCorrTwoFourier F₂₂ k₁ k₂ ξ₁ *
            φ₁ k₁ * φ₂ k₂ * ψ₁ ξ₁ * ψ₂ (k₁ + k₂ - ξ₁) := by
  have hred_μ : Integrable (fun p : Vec3 × Vec3 × Vec3 ↦ reducedCorrTwo F₂₂ p.1 p.2.1 p.2.2)
      μVec3Prod3 := hred
  obtain ⟨hH_int, hLHS_H⟩ :=
    corrFourierSchwartzPairing_eq_shear_integral htrans hred φ₁ φ₂ ψ₁ ψ₂
  rw [hLHS_H, integral_integral_swap hH_int]
  have hp_ev : ∀ p : Vec3 × Vec3 × Vec3,
      (∫ y₂ : Vec3, reducedCorrTwo F₂₂ p.1 p.2.1 p.2.2 *
          ((MeasureTheory.bochnerFourier (φ₁ : Vec3 → ℂ) (p.1 + y₂) *
            MeasureTheory.bochnerFourier (φ₂ : Vec3 → ℂ) (p.2.1 + y₂)) *
           (MeasureTheory.bochnerFourierInv (ψ₁ : Vec3 → ℂ) (p.2.2 + y₂) *
            MeasureTheory.bochnerFourierInv (ψ₂ : Vec3 → ℂ) y₂))) =
        reducedCorrTwo F₂₂ p.1 p.2.1 p.2.2 *
          ((((2 * Real.pi) ^ (-(3 : ℝ)) : ℝ) : ℂ) *
            ∫ k₁ : Vec3, ∫ k₂ : Vec3, ∫ ξ₁ : Vec3,
              Complex.exp (-Complex.I *
                ((inner ℝ k₁ p.1 + inner ℝ k₂ p.2.1 - inner ℝ ξ₁ p.2.2 : ℝ) : ℂ)) *
                (φ₁ k₁ * φ₂ k₂ * ψ₁ ξ₁ * ψ₂ (k₁ + k₂ - ξ₁))) := fun p ↦ by
    rw [integral_const_mul, reducedCorrTwo_fourier_kernel_eval φ₁ φ₂ ψ₁ ψ₂ p.1 p.2.1 p.2.2]
  simp_rw [hp_ev]
  have hΦψ₂ := integrable_schwartz_four_momentum φ₁ φ₂ ψ₁ ψ₂
  let K : (Vec3 × Vec3 × Vec3) → (Vec3 × Vec3 × Vec3) → ℂ := fun p q ↦
    Complex.exp (-Complex.I *
      ((inner ℝ q.1 p.1 + inner ℝ q.2.1 p.2.1 - inner ℝ q.2.2 p.2.2 : ℝ) : ℂ)) *
      reducedCorrTwo F₂₂ p.1 p.2.1 p.2.2 *
      (φ₁ q.1 * φ₂ q.2.1 * ψ₁ q.2.2 * ψ₂ (q.1 + q.2.1 - q.2.2))
  have hK_int : Integrable (Function.uncurry K) (μVec3Prod3.prod μVec3Prod3) :=
    (hred_μ.norm.mul_prod hΦψ₂.norm).mono'
      (((Continuous.aestronglyMeasurable (by fun_prop)).mul
          hred_μ.aestronglyMeasurable.comp_fst).mul hΦψ₂.aestronglyMeasurable.comp_snd)
      (.of_forall fun r ↦ by
        dsimp only [Function.uncurry, K]
        rw [norm_mul, norm_mul, norm_cexp_neg_I_mul_real, one_mul])
  have hLHS_K : (∫ p : Vec3 × Vec3 × Vec3,
        reducedCorrTwo F₂₂ p.1 p.2.1 p.2.2 *
          ((((2 * Real.pi) ^ (-(3 : ℝ)) : ℝ) : ℂ) *
            ∫ k₁ : Vec3, ∫ k₂ : Vec3, ∫ ξ₁ : Vec3,
              Complex.exp (-Complex.I *
                ((inner ℝ k₁ p.1 + inner ℝ k₂ p.2.1 - inner ℝ ξ₁ p.2.2 : ℝ) : ℂ)) *
                (φ₁ k₁ * φ₂ k₂ * ψ₁ ξ₁ * ψ₂ (k₁ + k₂ - ξ₁))) ∂μVec3Prod3) =
      (((2 * Real.pi) ^ (-(3 : ℝ)) : ℝ) : ℂ) *
        ∫ p : Vec3 × Vec3 × Vec3, ∫ q : Vec3 × Vec3 × Vec3, K p q ∂μVec3Prod3 ∂μVec3Prod3 := by
    rw [← integral_const_mul]
    refine integral_congr_ae (.of_forall fun p ↦ ?_)
    dsimp only
    rw [← integral_vec3Prod3_eq_iter (integrable_phase_mul
        (θ := fun q : Vec3 × Vec3 × Vec3 ↦
          inner ℝ q.1 p.1 + inner ℝ q.2.1 p.2.1 - inner ℝ q.2.2 p.2.2)
        (by fun_prop) hΦψ₂),
      ← mul_assoc, mul_comm (reducedCorrTwo F₂₂ p.1 p.2.1 p.2.2), mul_assoc, ← integral_const_mul]
    congr 1; exact integral_congr_ae (.of_forall fun q ↦ by dsimp only [K]; ring)
  rw [hLHS_K, integral_integral_swap hK_int]
  have hp_q : ∀ q : Vec3 × Vec3 × Vec3,
      (∫ p : Vec3 × Vec3 × Vec3, K p q ∂μVec3Prod3) =
        (((2 * Real.pi) ^ ((9 : ℝ) / 2) : ℝ) : ℂ) *
          (reducedCorrTwoFourier F₂₂ q.1 q.2.1 q.2.2 *
            φ₁ q.1 * φ₂ q.2.1 * ψ₁ q.2.2 * ψ₂ (q.1 + q.2.1 - q.2.2)) := fun q ↦ by
    dsimp only [K]
    rw [integral_mul_const, integral_vec3Prod3_eq_iter (integrable_phase_mul
        (θ := fun p : Vec3 × Vec3 × Vec3 ↦
          inner ℝ q.1 p.1 + inner ℝ q.2.1 p.2.1 - inner ℝ q.2.2 p.2.2)
        (by fun_prop) hred_μ),
      reducedCorrTwoFourier_def, Complex.real_smul, ← one_mul ((∫ x₁, _) * _),
      ← show (((2 * Real.pi) ^ ((9 : ℝ) / 2) : ℝ) : ℂ) *
          (((2 * Real.pi) ^ (-(9 : ℝ) / 2) : ℝ) : ℂ) = 1 by rw [two_pi_rpow_mul]; norm_num]; ring
  simp_rw [hp_q]
  have h9ne : (((2 * Real.pi) ^ ((9 : ℝ) / 2) : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.rpow_pos_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi) _).ne'
  have hq_final : Integrable (fun q : Vec3 × Vec3 × Vec3 ↦
      reducedCorrTwoFourier F₂₂ q.1 q.2.1 q.2.2 *
        φ₁ q.1 * φ₂ q.2.1 * ψ₁ q.2.2 * ψ₂ (q.1 + q.2.1 - q.2.2)) μVec3Prod3 :=
    ((hK_int.swap.integral_prod_left).const_mul (((2 * Real.pi) ^ ((9 : ℝ) / 2) : ℝ) : ℂ)⁻¹).congr
      (.of_forall fun q ↦ by
        dsimp only [Function.comp_apply, Prod.swap, Function.uncurry]
        rw [hp_q q, ← mul_assoc, inv_mul_cancel₀ h9ne, one_mul])
  rw [integral_const_mul, ← mul_assoc, two_pi_rpow_mul,
    show -(3 : ℝ) + 9 / 2 = 3 / 2 by norm_num, integral_vec3Prod3_eq_iter hq_final,
    Complex.real_smul]

/-- Support hyperplane containment:
the initial Gaussian support `({k₁ = ξ₁} × {k₂ = ξ₂}) ∪ ({k₁ = ξ₂} × {k₂ = ξ₁})` lies in
`{k₁ + k₂ = ξ₁ + ξ₂}`. -/
theorem gaussianSupport_subset_momentumHyperplane (k₁ k₂ ξ₁ ξ₂ : Vec3)
    (h : (k₁ = ξ₁ ∧ k₂ = ξ₂) ∨ (k₁ = ξ₂ ∧ k₂ = ξ₁)) :
    k₁ + k₂ = ξ₁ + ξ₂ := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rfl
  · exact add_comm _ _

end ReducedCorrTwoFourier

end Papers.arxiv_2605_02540
