module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Satyajyoti Achar, Md Hasan Ali Biswas,
   Ramesh Manna, "Characterization of Fourier transform of Hilbert space Valued functions",
   arXiv:2610.36957 (v1), https://arxiv.org/abs/2610.36957v1. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Distribution.SchwartzSpace.Deriv
public import Papers.arxiv_2610_36957.Defs

import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Distribution.SchwartzSpace.CompactSupport
import TauCeti.Analysis.Distribution.SchwartzSpace.Convolution
import TauCeti.Analysis.Distribution.SchwartzSpace.Cutoff
import TauCeti.Analysis.Distribution.SchwartzSpace.Deriv
import TauCeti.Analysis.Distribution.SchwartzSpace.Fourier

/-!
# Fourier Dualities and Triple-Operation Injectivity

This module establishes the Fourier transform and reflection identities for `hilbertProd`,
`scalarVecMul`, `hilbertConv`, `scalarVecConv`, and their distributional extensions
`distTripleConv` and `distTripleProd`, proves injectivity of `embedSchwartz`, and proves the
characterization of equality of tempered distributions in `SchwartzDual n H` via triple products
and triple convolutions (`L243` of `arXiv:2610.36957v1`).

## Main declarations

* `Papers.arxiv_2610_36957.fourier_reflectCLM`,
  `Papers.arxiv_2610_36957.fourier_fourier_eq_reflect`: reflection and double-Fourier laws.
* `Papers.arxiv_2610_36957.fourier_hilbertProd`,
  `Papers.arxiv_2610_36957.fourier_tripleConv`,
  `Papers.arxiv_2610_36957.fourier_tripleProd`: continuous convolution-product Fourier laws.
* `Papers.arxiv_2610_36957.embedSchwartz_injective`,
  `Papers.arxiv_2610_36957.distFourier_embedSchwartz`,
  `Papers.arxiv_2610_36957.distFourier_distTripleConv`,
  `Papers.arxiv_2610_36957.distFourier_distTripleProd`: distributional Fourier intertwining.
* `Papers.arxiv_2610_36957.distTripleProd_eq_iff`,
  `Papers.arxiv_2610_36957.distTripleConv_eq_iff`: injectivity of triple products/convolutions.

## Source correspondence

* `Fourier_Char.tex` (arXiv:2610.36957v1):
  Section 1 (`L102-104`, `L140-165`, `L243`).

## Formalization Notes

None in this module.
-/

public section

open Complex Filter LineDeriv MeasureTheory Set TopologicalSpace
open scoped ContDiff Convolution FourierTransform RealInnerProductSpace SchwartzMap Topology

namespace Papers.arxiv_2610_36957

section FourierAndReflection

variable {n : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Fourier transform commutes with reflection on `𝓢(E, F)`. -/
@[simp]
theorem fourier_reflectCLM {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F]
    [NormedSpace ℂ F] (f : 𝓢(E, F)) :
    𝓕 (reflectCLM E F f) = reflectCLM E F (𝓕 f) := by
  ext ξ
  rw [reflectCLM_apply, SchwartzMap.fourier_coe, SchwartzMap.fourier_coe, Real.fourier_eq,
    Real.fourier_eq, ← integral_neg_eq_self (μ := volume) _]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  simp [reflectCLM_apply, inner_neg_left, inner_neg_right]

/-- Inverse Fourier transform commutes with reflection on `𝓢(E, F)`. -/
@[simp]
theorem fourierInv_reflectCLM {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F]
    [NormedSpace ℂ F] (f : 𝓢(E, F)) :
    𝓕⁻ (reflectCLM E F f) = reflectCLM E F (𝓕⁻ f) := by
  ext ξ
  rw [reflectCLM_apply, SchwartzMap.fourierInv_apply_eq_fourier_neg,
    SchwartzMap.fourierInv_apply_eq_fourier_neg]
  exact congrArg (fun g : 𝓢(E, F) ↦ g (-ξ)) (fourier_reflectCLM f)

/-- Double Fourier transform equals reflection. -/
theorem fourier_fourier_eq_reflect {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F]
    [NormedSpace ℂ F] [CompleteSpace F] (f : 𝓢(E, F)) :
    𝓕 (𝓕 f) = reflectCLM E F f := by
  ext x
  have h : 𝓕⁻ (𝓕 f) (-x) = 𝓕 (𝓕 f) (- -x) :=
    SchwartzMap.fourierInv_apply_eq_fourier_neg (𝓕 f) (-x)
  rw [neg_neg, FourierTransform.fourierInv_fourier_eq] at h
  exact h.symm

/-- Reflection distributes over `hilbertProd`. -/
@[simp]
theorem reflectCLM_hilbertProd (f g : 𝓢(EuclideanSpace ℝ (Fin n), H)) :
    reflectCLM _ ℂ (hilbertProd f g) = hilbertProd (reflectCLM _ H f) (reflectCLM _ H g) := by
  ext x
  simp

/-- Reflection distributes over `scalarVecMul`. -/
@[simp]
theorem reflectCLM_scalarVecMul (h : 𝓢(EuclideanSpace ℝ (Fin n), ℂ))
    (g : 𝓢(EuclideanSpace ℝ (Fin n), H)) :
    reflectCLM _ H (scalarVecMul h g) = scalarVecMul (reflectCLM _ ℂ h) (reflectCLM _ H g) := by
  ext x
  simp

/-- Reflection distributes over `hilbertConv`. -/
@[simp]
theorem reflectCLM_hilbertConv (f g : 𝓢(EuclideanSpace ℝ (Fin n), H)) :
    reflectCLM _ ℂ (hilbertConv f g) = hilbertConv (reflectCLM _ H f) (reflectCLM _ H g) := by
  rw [hilbertConv_def, hilbertConv_def, fourier_reflectCLM, fourier_reflectCLM,
    ← reflectCLM_hilbertProd, fourierInv_reflectCLM]

/-- `distReflect` extends `reflectCLM` on `S_H` via `embedSchwartz`. -/
@[simp]
theorem distReflect_embedSchwartz (f : 𝓢(EuclideanSpace ℝ (Fin n), H)) :
    distReflect (embedSchwartz f) = embedSchwartz (reflectCLM _ H f) := by
  ext φ
  rw [distReflect_apply, embedSchwartz_apply, embedSchwartz_apply,
    ← integral_neg_eq_self (μ := volume) _]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  simp [reflectCLM_apply]

/-- `distTripleProd` on an embedded Schwartz function agrees with `((f × g) ■ h)`. -/
@[simp]
theorem distTripleProd_embedSchwartz (f g h : 𝓢(EuclideanSpace ℝ (Fin n), H)) :
    distTripleProd (embedSchwartz f) g h =
      embedSchwartz (scalarVecMul (hilbertProd f g) h) := by
  ext φ
  rw [distTripleProd_apply, embedSchwartz_apply, embedSchwartz_apply]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  simp only [scalarVecMul_apply, hilbertProd_apply, reflectCLM_apply, neg_neg,
    inner_smul_right, inner_smul_left, mul_comm, inner_conj_symm]

private theorem fourier_schwartz_inj {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F]
    [NormedSpace ℂ F] [CompleteSpace F] {f g : 𝓢(E, F)} (h : 𝓕 f = 𝓕 g) : f = g := by
  simpa only [FourierTransform.fourierInv_fourier_eq] using congrArg 𝓕⁻ h

variable [CompleteSpace H]

/-- Fourier transform of `hilbertProd f g` equals `hilbertConv (𝓕 f) (𝓕 g)`. -/
@[simp]
theorem fourier_hilbertProd (f g : 𝓢(EuclideanSpace ℝ (Fin n), H)) :
    𝓕 (hilbertProd f g) = hilbertConv (𝓕 f) (𝓕 g) := by
  rw [hilbertConv_def, fourier_fourier_eq_reflect, fourier_fourier_eq_reflect,
    ← reflectCLM_hilbertProd, fourierInv_reflectCLM]
  ext ξ
  rw [reflectCLM_apply, SchwartzMap.fourierInv_apply_eq_fourier_neg, neg_neg]

/-- Reflection distributes over `scalarVecConv`. -/
@[simp]
theorem reflectCLM_scalarVecConv (h : 𝓢(EuclideanSpace ℝ (Fin n), ℂ))
    (g : 𝓢(EuclideanSpace ℝ (Fin n), H)) :
    reflectCLM _ H (scalarVecConv h g) = scalarVecConv (reflectCLM _ ℂ h) (reflectCLM _ H g) := by
  apply fourier_schwartz_inj
  rw [fourier_reflectCLM, fourier_scalarVecConv, fourier_scalarVecConv, fourier_reflectCLM,
    fourier_reflectCLM, reflectCLM_scalarVecMul]

/-- Convolution-to-product theorem `((f * g) ⊙ h)ˆ = (fˆ × gˆ) ■ hˆ` (`L102`). -/
theorem fourier_tripleConv (f g h : 𝓢(EuclideanSpace ℝ (Fin n), H)) :
    𝓕 (scalarVecConv (hilbertConv f g) h) =
      scalarVecMul (hilbertProd (𝓕 f) (𝓕 g)) (𝓕 h) := by
  rw [fourier_scalarVecConv, fourier_hilbertConv]

/-- Product-to-convolution theorem `((f × g) ■ h)ˆ = (fˆ * gˆ) ⊙ hˆ` (`L142`). -/
theorem fourier_tripleProd (f g h : 𝓢(EuclideanSpace ℝ (Fin n), H)) :
    𝓕 (scalarVecMul (hilbertProd f g) h) =
      scalarVecConv (hilbertConv (𝓕 f) (𝓕 g)) (𝓕 h) := by
  apply fourier_schwartz_inj
  rw [fourier_scalarVecConv, fourier_hilbertConv, fourier_fourier_eq_reflect,
    fourier_fourier_eq_reflect, fourier_fourier_eq_reflect, fourier_fourier_eq_reflect,
    ← reflectCLM_hilbertProd, ← reflectCLM_scalarVecMul]

omit [CompleteSpace H] in
/-- The canonical embedding `embedSchwartz : S_H → S_H'` is injective. -/
theorem embedSchwartz_injective :
    Function.Injective (embedSchwartz (n := n) (H := H)) := by
  intro f g hfg
  have hsub := congrArg (fun Λ : SchwartzDual n H ↦ Λ (f - g)) hfg
  simp only [embedSchwartz_apply] at hsub
  have hint1 : Integrable (fun x ↦ inner ℂ (f x) ((f - g) x)) :=
    (SchwartzMap.pairing (bilinInnerRev H) (f - g) f).integrable
  have hint2 : Integrable (fun x ↦ inner ℂ (g x) ((f - g) x)) :=
    (SchwartzMap.pairing (bilinInnerRev H) (f - g) g).integrable
  have h0 : ∫ x : EuclideanSpace ℝ (Fin n), inner ℂ ((f - g) x) ((f - g) x) = 0 := by
    have hEq : (fun x : EuclideanSpace ℝ (Fin n) ↦ inner ℂ ((f - g) x) ((f - g) x)) =
        fun x ↦ inner ℂ (f x) ((f - g) x) - inner ℂ (g x) ((f - g) x) := by
      ext x
      rw [sub_apply, inner_sub_left]
    rw [hEq, integral_sub hint1 hint2, sub_eq_zero]
    exact hsub
  have hint_fg : Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦
      inner ℂ ((f - g) x) ((f - g) x)) :=
    (SchwartzMap.pairing (bilinInnerRev H) (f - g) (f - g)).integrable
  have hre : ∫ x : EuclideanSpace ℝ (Fin n), ‖(f - g) x‖ ^ 2 = 0 := by
    have hre0 := congrArg Complex.re h0
    change Complex.reCLM (∫ x, inner ℂ ((f - g) x) ((f - g) x)) = 0 at hre0
    rw [← Complex.reCLM.integral_comp_comm hint_fg] at hre0
    refine Eq.trans ?_ hre0
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    exact (inner_self_eq_norm_sq (𝕜 := ℂ) ((f - g) x)).symm
  have hint_norm : Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦ ‖(f - g) x‖ ^ 2) := by
    convert hint_fg.re using 1
    ext x
    exact (inner_self_eq_norm_sq (𝕜 := ℂ) ((f - g) x)).symm
  have hae : (fun x : EuclideanSpace ℝ (Fin n) ↦ ‖(f - g) x‖ ^ 2) =ᵐ[volume] 0 :=
    (integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _) hint_norm).mp hre
  have hcont : Continuous (fun x : EuclideanSpace ℝ (Fin n) ↦ ‖(f - g) x‖ ^ 2) :=
    (f - g).continuous.norm.pow 2
  have hzero : (fun x : EuclideanSpace ℝ (Fin n) ↦ ‖(f - g) x‖ ^ 2) = 0 :=
    (hcont.ae_eq_iff_eq volume continuous_zero).mp hae
  ext1 x
  have hx : ‖(f - g) x‖ ^ 2 = 0 := congrFun hzero x
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hx))

/-- `distFourier` extends `𝓕` on `S_H` via `embedSchwartz`. -/
@[simp]
theorem distFourier_embedSchwartz (f : 𝓢(EuclideanSpace ℝ (Fin n), H)) :
    distFourier (embedSchwartz f) = embedSchwartz (𝓕 f) := by
  ext φ
  rw [distFourier_apply, embedSchwartz_apply, embedSchwartz_apply]
  have hcomp : ∀ x : EuclideanSpace ℝ (Fin n),
      inner ℂ (f x) (𝓕⁻ φ x) =
        inner ℂ (f x) (∫ ξ, Real.fourierChar (inner ℝ x ξ) • φ ξ) := fun x ↦ by
    rw [SchwartzMap.fourierInv_coe, Real.fourierInv_eq]
    congr 1
    refine integral_congr_ae (Filter.Eventually.of_forall fun ξ ↦ ?_)
    dsimp only
    rw [real_inner_comm]
  simp_rw [hcomp]
  have hφ_int (x : EuclideanSpace ℝ (Fin n)) :
      Integrable (fun ξ : EuclideanSpace ℝ (Fin n) ↦
        Real.fourierChar (inner ℝ x ξ) • φ ξ) :=
    φ.integrable.norm.mono'
      (((Real.continuous_fourierChar.comp (continuous_const.inner continuous_id)).smul
        φ.continuous).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun ξ ↦ by simp [Circle.norm_smul])
  have hint_inner (x : EuclideanSpace ℝ (Fin n)) :
      inner ℂ (f x) (∫ ξ, Real.fourierChar (inner ℝ x ξ) • φ ξ) =
        ∫ ξ, inner ℂ (f x) (Real.fourierChar (inner ℝ x ξ) • φ ξ) :=
    (innerSL ℂ (f x)).integral_comp_comm (hφ_int x) |>.symm
  simp_rw [hint_inner]
  have hint_prod :
      Integrable (Function.uncurry fun (x ξ : EuclideanSpace ℝ (Fin n)) ↦
        inner ℂ (f x) (Real.fourierChar (inner ℝ x ξ) • φ ξ)) := by
    refine Integrable.mono' (Integrable.mul_prod f.integrable.norm φ.integrable.norm) ?_ ?_
    · refine AEStronglyMeasurable.inner ?_ ?_
      · exact (f.continuous.comp continuous_fst).aestronglyMeasurable
      · exact ((Real.continuous_fourierChar.comp (continuous_fst.inner continuous_snd)).smul
          (φ.continuous.comp continuous_snd)).aestronglyMeasurable
    · refine Filter.Eventually.of_forall fun p ↦ ?_
      refine (norm_inner_le_norm _ _).trans ?_
      simp [Circle.norm_smul]
  rw [integral_integral_swap hint_prod]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ξ ↦ ?_)
  have hexp : ∀ x : EuclideanSpace ℝ (Fin n),
      inner ℂ (f x) (Real.fourierChar (inner ℝ x ξ) • φ ξ) =
        inner ℂ (Real.fourierChar (-inner ℝ x ξ) • f x) (φ ξ) := fun x ↦ by
    rw [Circle.smul_def, Circle.smul_def, inner_smul_right, inner_smul_left]
    congr 1
    rw [Real.fourierChar_apply, Real.fourierChar_apply, ← Complex.exp_conj]
    congr 1
    simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]
    push_cast
    ring
  simp_rw [hexp]
  have hf_int : Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦
      Real.fourierChar (-inner ℝ x ξ) • f x) :=
    f.integrable.norm.mono'
      (((Real.continuous_fourierChar.comp (continuous_id.inner continuous_const).neg).smul
        f.continuous).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun x ↦ by simp [Circle.norm_smul])
  have hconj := (innerSL ℂ (φ ξ)).integral_comp_comm hf_int
  simp only [innerSL_apply_apply] at hconj
  have hflip : ∫ x, inner ℂ (Real.fourierChar (-inner ℝ x ξ) • f x) (φ ξ) =
      starRingEnd ℂ (∫ x, inner ℂ (φ ξ)
        (Real.fourierChar (-inner ℝ x ξ) • f x)) := by
    rw [← integral_conj]
    congr 1
    ext x
    exact (inner_conj_symm _ _).symm
  rw [hflip, hconj, inner_conj_symm, SchwartzMap.fourier_coe, Real.fourier_eq]

/-- `distFourierInv` extends `𝓕⁻` on `S_H` via `embedSchwartz`. -/
@[simp]
theorem distFourierInv_embedSchwartz (f : 𝓢(EuclideanSpace ℝ (Fin n), H)) :
    distFourierInv (embedSchwartz f) = embedSchwartz (𝓕⁻ f) := by
  have h : distFourier (embedSchwartz (𝓕⁻ f)) = embedSchwartz f := by
    rw [distFourier_embedSchwartz, FourierTransform.fourier_fourierInv_eq]
  rw [← h, distFourierInv_distFourier]

/-- Fourier intertwining `((Λ ⧆ g) ⊛ h)ˆ = (Λˆ ■ gˆ) ⊗ hˆ` (`L163`). -/
@[simp]
theorem distFourier_distTripleConv (Λ : SchwartzDual n H)
    (g h : 𝓢(EuclideanSpace ℝ (Fin n), H)) :
    distFourier (distTripleConv Λ g h) = distTripleProd (distFourier Λ) (𝓕 g) (𝓕 h) := by
  ext φ
  rw [distFourier_apply, distTripleConv_apply, distTripleProd_apply, distFourier_apply]
  congr 1
  apply fourier_schwartz_inj
  rw [fourier_tripleConv, FourierTransform.fourier_fourierInv_eq,
    FourierTransform.fourier_fourierInv_eq, fourier_reflectCLM, fourier_reflectCLM]

/-- Fourier intertwining `((Λ ■ g) ⊗ h)ˆ = (Λˆ ⧆ gˆ) ⊛ hˆ` (`L164`). -/
@[simp]
theorem distFourier_distTripleProd (Λ : SchwartzDual n H)
    (g h : 𝓢(EuclideanSpace ℝ (Fin n), H)) :
    distFourier (distTripleProd Λ g h) = distTripleConv (distFourier Λ) (𝓕 g) (𝓕 h) := by
  ext φ
  rw [distFourier_apply, distTripleProd_apply, distTripleConv_apply, distFourier_apply]
  congr 1
  apply fourier_schwartz_inj
  rw [fourier_tripleProd, FourierTransform.fourier_fourierInv_eq,
    FourierTransform.fourier_fourierInv_eq, fourier_reflectCLM, fourier_reflectCLM]

/-- `distTripleConv` on an embedded Schwartz function agrees with `((f * g) ⊙ h)`. -/
@[simp]
theorem distTripleConv_embedSchwartz (f g h : 𝓢(EuclideanSpace ℝ (Fin n), H)) :
    distTripleConv (embedSchwartz f) g h =
      embedSchwartz (scalarVecConv (hilbertConv f g) h) := by
  have hF : distFourier (distTripleConv (embedSchwartz f) g h) =
      distFourier (embedSchwartz (scalarVecConv (hilbertConv f g) h)) := by
    rw [distFourier_distTripleConv, distFourier_embedSchwartz, distFourier_embedSchwartz,
      distTripleProd_embedSchwartz, fourier_tripleConv]
  have hinv := congrArg distFourierInv hF
  simpa only [distFourierInv_distFourier] using hinv

omit [CompleteSpace H] in
/-- Equality of distributions is equivalent to equality of all triple products (`L243`). -/
theorem distTripleProd_eq_iff (Λ₁ Λ₂ : SchwartzDual n H) :
    Λ₁ = Λ₂ ↔ ∀ g h : 𝓢(EuclideanSpace ℝ (Fin n), H),
      distTripleProd Λ₁ g h = distTripleProd Λ₂ g h := by
  refine ⟨fun h g _ ↦ h ▸ rfl, fun h ↦ ?_⟩
  by_cases hH : Nontrivial H
  · obtain ⟨u₀, hu₀⟩ := exists_ne (0 : H)
    let u : H := ‖u₀‖⁻¹ • u₀
    have hu : ‖u‖ = 1 := norm_smul_inv_norm hu₀
    have hu_inner : inner ℂ u u = 1 := by
      rw [inner_self_eq_norm_sq_to_K, hu]; norm_num
    let φb : ContDiffBump (0 : EuclideanSpace ℝ (Fin n)) := ⟨1, 2, zero_lt_one, one_lt_two⟩
    let χ : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ (φb x) ^ 2
    have hχ_cd : ContDiff ℝ ∞ χ := φb.contDiff.pow 2
    have hχ_supp : HasCompactSupport χ :=
      φb.hasCompactSupport.comp_left (g := fun t : ℝ ↦ t ^ 2) (by norm_num)
    have hχ1 : χ =ᶠ[𝓝 0] 1 := by
      filter_upwards [φb.eventuallyEq_one] with x hx
      simp [χ, hx]
    ext f
    have hseq : ∀ N : ℕ,
        Λ₁ (SchwartzMap.smulLeftCLM H (fun x ↦ (χ (((2 : ℝ) ^ N)⁻¹ • x) : ℂ)) f) =
          Λ₂ (SchwartzMap.smulLeftCLM H (fun x ↦ (χ (((2 : ℝ) ^ N)⁻¹ • x) : ℂ)) f) := by
      intro N
      let ψ_fn : EuclideanSpace ℝ (Fin n) → ℂ := fun x ↦ (φb (((2 : ℝ) ^ N)⁻¹ • x) : ℂ)
      have hψ_supp : HasCompactSupport ψ_fn := by
        have hc : ((2 : ℝ) ^ N)⁻¹ ≠ 0 := inv_ne_zero (by positivity)
        exact (φb.hasCompactSupport.comp_smul hc).comp_left Complex.ofReal_zero
      have hψ_cd : ContDiff ℝ ∞ ψ_fn :=
        Complex.ofRealCLM.contDiff.comp (φb.contDiff.comp (by fun_prop))
      let ψ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ) := hψ_supp.toSchwartzMap hψ_cd
      let v : 𝓢(EuclideanSpace ℝ (Fin n), H) := tensorVec ψ u
      have hEq :
          scalarVecMul (hilbertProd v (reflectCLM _ H v)) (reflectCLM _ H (reflectCLM _ H f)) =
            SchwartzMap.smulLeftCLM H (fun x ↦ (χ (((2 : ℝ) ^ N)⁻¹ • x) : ℂ)) f := by
        ext x
        have hψ_tg : (fun x ↦ (χ (((2 : ℝ) ^ N)⁻¹ • x) : ℂ)).HasTemperateGrowth := by
          have hc : ((2 : ℝ) ^ N)⁻¹ ≠ 0 := inv_ne_zero (by positivity)
          have hsupp : HasCompactSupport (fun x ↦ (χ (((2 : ℝ) ^ N)⁻¹ • x) : ℂ)) :=
            (hχ_supp.comp_smul hc).comp_left Complex.ofReal_zero
          exact hsupp.hasTemperateGrowth
            (Complex.ofRealCLM.contDiff.comp (hχ_cd.comp (by fun_prop)))
        simp only [scalarVecMul_apply, hilbertProd_apply, reflectCLM_apply, neg_neg, v,
          tensorVec_apply, SchwartzMap.smulLeftCLM_apply_apply hψ_tg, inner_smul_left,
          inner_smul_right, hu_inner, mul_one, ψ, HasCompactSupport.toSchwartzMap_toFun, ψ_fn, χ]
        simp only [Complex.conj_ofReal, ← sq, Complex.ofReal_pow]
      have happ := congrArg (fun Λ : SchwartzDual n H ↦ Λ v) (h (reflectCLM _ H f) v)
      simpa only [distTripleProd_apply, hEq] using happ
    have htend :
        Tendsto (fun N : ℕ ↦
          SchwartzMap.smulLeftCLM H (fun x ↦ (χ (((2 : ℝ) ^ N)⁻¹ • x) : ℂ)) f)
          atTop (𝓝 f) := by
      have h1 := (SchwartzMap.tendsto_smulLeftCLM_comp_smul hχ_cd hχ_supp hχ1 f).comp
        (tendsto_inv_atTop_zero.comp (tendsto_pow_atTop_atTop_of_one_lt (one_lt_two (α := ℝ))))
      refine h1.congr fun N ↦ ?_
      have hc : (fun x ↦ χ (((2 : ℝ) ^ N)⁻¹ • x)).HasTemperateGrowth := by fun_prop
      rw [Function.comp_apply, Function.comp_apply, ← SchwartzMap.smulLeftCLM_ofReal ℂ hc,
        RCLike.ofReal_eq_complex_ofReal]
    exact tendsto_nhds_unique (Λ₁.continuous.continuousAt.tendsto.comp htend)
      ((Λ₂.continuous.continuousAt.tendsto.comp htend).congr'
        (Filter.Eventually.of_forall fun N ↦ (hseq N).symm))
  · let : Subsingleton H := not_nontrivial_iff_subsingleton.mp hH
    ext f
    have hf0 : f = 0 := by ext x; exact Subsingleton.elim _ _
    rw [hf0, map_zero, map_zero]

/-- Equality of distributions is equivalent to equality of all triple convolutions (`L243`). -/
theorem distTripleConv_eq_iff (Λ₁ Λ₂ : SchwartzDual n H) :
    Λ₁ = Λ₂ ↔ ∀ g h : 𝓢(EuclideanSpace ℝ (Fin n), H),
      distTripleConv Λ₁ g h = distTripleConv Λ₂ g h := by
  refine ⟨fun h g _ ↦ h ▸ rfl, fun h ↦ ?_⟩
  have hF : distFourier Λ₁ = distFourier Λ₂ := by
    rw [distTripleProd_eq_iff]
    intro G H_s
    have h1 := congrArg distFourier (h (𝓕⁻ G) (𝓕⁻ H_s))
    simpa only [distFourier_distTripleConv, FourierTransform.fourier_fourierInv_eq] using h1
  have hinv := congrArg distFourierInv hF
  simpa only [distFourierInv_distFourier] using hinv

end FourierAndReflection

end Papers.arxiv_2610_36957
