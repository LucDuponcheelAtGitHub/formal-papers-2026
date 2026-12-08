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

public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
public import Mathlib.Analysis.Distribution.Support
public import Mathlib.Analysis.Fourier.Convolution
public import Mathlib.Analysis.Fourier.ZMod
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import TauCeti.Analysis.Distribution.SchwartzSpace.Gaussian

import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import TauCeti.Analysis.Distribution.SchwartzSpace.Convolution
import TauCeti.Analysis.Distribution.SchwartzSpace.Fourier
import TauCeti.Analysis.Fourier.ChangeOfVariables

/-!
# Core Definitions for Hilbert-Space-Valued Fourier Characterization

This module sets up the canonical Schwartz space `S_H = 𝓢(EuclideanSpace ℝ (Fin n), H)`,
its topological dual `S_H' = 𝓢(EuclideanSpace ℝ (Fin n), H) →L[ℂ] ℂ`, the vector-valued
convolutions `*`, `⊙` and products `×`, `■` on `S_H`, their extensions `(· ⧆ ·) ⊛ ·` and
`(· ■ ·) ⊗ ·` to `S_H' × S_H × S_H`, Dirac distributions `δ_y^k`, constant distributions,
orthogonality to a Hilbert-basis vector `e_k`, and the corresponding operations on `ZMod n → H`.

## Main declarations

* `Papers.arxiv_2610_36957.SchwartzDual`: dual space `S_H'`.
* `Papers.arxiv_2610_36957.hilbertConv`, `Papers.arxiv_2610_36957.scalarVecConv`:
  Hilbert-inner-product and scalar-vector Schwartz convolutions (`*`, `⊙`).
* `Papers.arxiv_2610_36957.hilbertProd`, `Papers.arxiv_2610_36957.scalarVecMul`:
  reflected inner product (`×`) and pointwise scalar multiplication (`■`).
* `Papers.arxiv_2610_36957.distTripleConv`, `Papers.arxiv_2610_36957.distTripleProd`:
  distributional triple operations `(Λ ⧆ g) ⊛ h` and `(Λ ■ g) ⊗ h`.
* `Papers.arxiv_2610_36957.constDist`, `Papers.arxiv_2610_36957.deltaVec`,
  `Papers.arxiv_2610_36957.IsOrthoTo`, `Papers.arxiv_2610_36957.embedSchwartz`:
  standard distributions and orthogonality in `S_H'`.
* `Papers.arxiv_2610_36957.discConv`, `Papers.arxiv_2610_36957.discScalarConv`,
  `Papers.arxiv_2610_36957.discProd`, `Papers.arxiv_2610_36957.discScalarMul`:
  discrete convolution and product operations on `ZMod n → H`.

## Source correspondence

* `Fourier_Char.tex` (arXiv:2610.36957v1):
  Section 1 (definitions of `S_H`, `S_H'`, `(91)`, `(95)`, `(99)`, `(156)`, `(160)`,
  orthogonality `L176-178`, `δ_y^k` `L220`, `u ∈ S_H'` `L224`) and Section 4 (`L1418-1431`).

## Formalization Notes

None in this module (pure definitions and identities).
-/

public section

open Complex Filter MeasureTheory Set TopologicalSpace
open scoped Convolution FourierTransform RealInnerProductSpace SchwartzMap Topology

namespace Papers.arxiv_2610_36957

/-! ### Continuous Hilbert-Valued Schwartz Space and Dual -/

section ContinuousDefs

variable {n : ℕ}

/-- Abbreviation for the topological dual `S_H'` of `𝓢(EuclideanSpace ℝ (Fin n), H)`. -/
abbrev SchwartzDual (n : ℕ) (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] :=
  𝓢(EuclideanSpace ℝ (Fin n), H) →L[ℂ] ℂ

/-- Continuous `ℝ`-bilinear reversed inner product `(u, v) ↦ inner ℂ v u`, matching the
paper's first-argument-linear convention `⟨u, v⟩`. -/
@[expose] noncomputable def bilinInnerRev (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] : H →L[ℝ] H →L[ℝ] ℂ :=
  LinearMap.mkContinuous₂
    { toFun := fun u ↦
        { toFun := fun v ↦ inner ℂ v u
          map_add' := fun v₁ v₂ ↦ inner_add_left v₁ v₂ u
          map_smul' := fun c v ↦ by
            simp only [RingHom.id_apply]
            exact inner_smul_real_left v u c }
      map_add' := fun u₁ u₂ ↦ by ext v; exact inner_add_right v u₁ u₂
      map_smul' := fun c u ↦ by
        ext v
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, RingHom.id_apply]
        exact inner_smul_real_right v u c }
    1 (fun u v ↦ by simpa [one_mul, mul_comm] using norm_inner_le_norm v u)

/-- Evaluation of `bilinInnerRev`. -/
@[simp, grind =]
theorem bilinInnerRev_apply {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (u v : H) : bilinInnerRev H u v = inner ℂ v u := by
  rfl

/-- Continuous `ℂ`-bilinear scalar multiplication `ℂ →L[ℂ] H →L[ℂ] H`. -/
@[expose] noncomputable def bilinCSmul (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] : ℂ →L[ℂ] H →L[ℂ] H :=
  ContinuousLinearMap.lsmul ℂ ℂ

/-- Evaluation of `bilinCSmul`. -/
@[simp, grind =]
theorem bilinCSmul_apply {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (c : ℂ) (u : H) : bilinCSmul H c u = c • u := by
  rfl

/-- Reflection map `f ↦ (x ↦ f (-x))` as a `ℂ`-continuous linear map on `𝓢(E, F)`. -/
@[expose] noncomputable def reflectCLM (E F : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] : 𝓢(E, F) →L[ℂ] 𝓢(E, F) :=
  SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (LinearIsometryEquiv.neg ℝ (E := E))

/-- Reflection evaluation on a Schwartz function. -/
@[simp, grind =]
theorem reflectCLM_apply {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] (f : 𝓢(E, F)) (x : E) :
    reflectCLM E F f x = f (-x) := by
  rfl

/-- Double reflection is the identity. -/
@[simp]
theorem reflectCLM_reflectCLM {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] (f : 𝓢(E, F)) :
    reflectCLM E F (reflectCLM E F f) = f := by
  ext x
  simp

section Operations

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Reflected Hilbert inner-product pairing `(f × g)(x) = inner ℂ (g (-x)) (f x)`. -/
@[expose] noncomputable def hilbertProd (f g : 𝓢(EuclideanSpace ℝ (Fin n), H)) :
    𝓢(EuclideanSpace ℝ (Fin n), ℂ) :=
  SchwartzMap.pairing (bilinInnerRev H) f (reflectCLM _ H g)

/-- Definitional unfolding of `hilbertProd`. -/
theorem hilbertProd_def (f g : 𝓢(EuclideanSpace ℝ (Fin n), H)) :
    hilbertProd f g = SchwartzMap.pairing (bilinInnerRev H) f (reflectCLM _ H g) := by
  rfl

/-- Pointwise evaluation of `hilbertProd`: `(f × g)(x) = inner ℂ (g (-x)) (f x)`. -/
@[simp, grind =]
theorem hilbertProd_apply (f g : 𝓢(EuclideanSpace ℝ (Fin n), H))
    (x : EuclideanSpace ℝ (Fin n)) :
    hilbertProd f g x = inner ℂ (g (-x)) (f x) := by
  rfl

/-- Left-argument continuous `ℂ`-linear map `( · × g)`. -/
@[expose] noncomputable def hilbertProdLeftCLM (g : 𝓢(EuclideanSpace ℝ (Fin n), H)) :
    𝓢(EuclideanSpace ℝ (Fin n), H) →L[ℂ] 𝓢(EuclideanSpace ℝ (Fin n), ℂ) :=
  { toFun := fun f ↦ hilbertProd f g
    map_add' := fun f₁ f₂ ↦ by ext x; simp [inner_add_right]
    map_smul' := fun c f ↦ by ext x; simp [inner_smul_right]
    cont := SchwartzMap.pairing_continuous_left (bilinInnerRev H) (reflectCLM _ H g) }

/-- Evaluation of `hilbertProdLeftCLM`. -/
@[simp]
theorem hilbertProdLeftCLM_apply (g f : 𝓢(EuclideanSpace ℝ (Fin n), H)) :
    hilbertProdLeftCLM g f = hilbertProd f g := by
  rfl

/-- Pointwise scalar-vector multiplication `(h ■ g)(x) = h x • g x`. -/
noncomputable def scalarVecMul (h : 𝓢(EuclideanSpace ℝ (Fin n), ℂ))
    (g : 𝓢(EuclideanSpace ℝ (Fin n), H)) :
    𝓢(EuclideanSpace ℝ (Fin n), H) :=
  SchwartzMap.smulLeftCLM H (h : EuclideanSpace ℝ (Fin n) → ℂ) g

/-- Definitional unfolding of `scalarVecMul`. -/
theorem scalarVecMul_def (h : 𝓢(EuclideanSpace ℝ (Fin n), ℂ))
    (g : 𝓢(EuclideanSpace ℝ (Fin n), H)) :
    scalarVecMul h g = SchwartzMap.smulLeftCLM H (h : EuclideanSpace ℝ (Fin n) → ℂ) g := by
  rfl

/-- Pointwise evaluation of `scalarVecMul`. -/
@[simp, grind =]
theorem scalarVecMul_apply (h : 𝓢(EuclideanSpace ℝ (Fin n), ℂ))
    (g : 𝓢(EuclideanSpace ℝ (Fin n), H)) (x : EuclideanSpace ℝ (Fin n)) :
    scalarVecMul h g x = h x • g x :=
  SchwartzMap.smulLeftCLM_apply_apply h.hasTemperateGrowth g x

/-- Left-argument continuous `ℂ`-linear map `( · ■ g)`. -/
noncomputable def scalarVecMulLeftCLM (g : 𝓢(EuclideanSpace ℝ (Fin n), H)) :
    𝓢(EuclideanSpace ℝ (Fin n), ℂ) →L[ℂ] 𝓢(EuclideanSpace ℝ (Fin n), H) :=
  SchwartzMap.pairing (bilinCSmul H).flip g

/-- Evaluation of `scalarVecMulLeftCLM`. -/
@[simp]
theorem scalarVecMulLeftCLM_apply (g : 𝓢(EuclideanSpace ℝ (Fin n), H))
    (h : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) :
    scalarVecMulLeftCLM g h = scalarVecMul h g := by
  ext x
  simp [scalarVecMulLeftCLM]

/-- Scalar-vector convolution `(f ⊙ g)(x) = ∫ y, f y • g (x - y) = ∫ y, f (x - y) • g y`. -/
@[expose] noncomputable def scalarVecConv (f : 𝓢(EuclideanSpace ℝ (Fin n), ℂ))
    (g : 𝓢(EuclideanSpace ℝ (Fin n), H)) :
    𝓢(EuclideanSpace ℝ (Fin n), H) :=
  SchwartzMap.convolution (bilinCSmul H) f g

/-- Definitional unfolding of `scalarVecConv`. -/
theorem scalarVecConv_def (f : 𝓢(EuclideanSpace ℝ (Fin n), ℂ))
    (g : 𝓢(EuclideanSpace ℝ (Fin n), H)) :
    scalarVecConv f g = SchwartzMap.convolution (bilinCSmul H) f g := by
  rfl

/-- Right-argument continuous `ℂ`-linear map `(f ⊙ ·)`. -/
@[expose] noncomputable def scalarVecConvRightCLM (f : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) :
    𝓢(EuclideanSpace ℝ (Fin n), H) →L[ℂ] 𝓢(EuclideanSpace ℝ (Fin n), H) :=
  SchwartzMap.convolution (bilinCSmul H) f

/-- Evaluation of `scalarVecConvRightCLM`. -/
@[simp]
theorem scalarVecConvRightCLM_apply (f : 𝓢(EuclideanSpace ℝ (Fin n), ℂ))
    (g : 𝓢(EuclideanSpace ℝ (Fin n), H)) :
    scalarVecConvRightCLM f g = scalarVecConv f g := by
  rfl

/-- Left-argument continuous `ℂ`-linear map `( · ⊙ g)`. -/
@[expose] noncomputable def scalarVecConvLeftCLM (g : 𝓢(EuclideanSpace ℝ (Fin n), H)) :
    𝓢(EuclideanSpace ℝ (Fin n), ℂ) →L[ℂ] 𝓢(EuclideanSpace ℝ (Fin n), H) :=
  SchwartzMap.convolution (bilinCSmul H).flip g

/-- Evaluation of `scalarVecConvLeftCLM`. -/
@[simp]
theorem scalarVecConvLeftCLM_apply (g : 𝓢(EuclideanSpace ℝ (Fin n), H))
    (f : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) :
    scalarVecConvLeftCLM g f = scalarVecConv f g := by
  rw [scalarVecConvLeftCLM, SchwartzMap.convolution_flip, scalarVecConv_def]

/-- Hilbert-valued convolution `(f * g)(x) = ∫ y, inner ℂ (g (x - y)) (f y)`, defined via
inverse Fourier transform of `hilbertProd (𝓕 f) (𝓕 g)`. -/
@[expose] noncomputable def hilbertConv (f g : 𝓢(EuclideanSpace ℝ (Fin n), H)) :
    𝓢(EuclideanSpace ℝ (Fin n), ℂ) :=
  𝓕⁻ (hilbertProd (𝓕 f) (𝓕 g))

/-- Definitional unfolding of `hilbertConv`. -/
theorem hilbertConv_def (f g : 𝓢(EuclideanSpace ℝ (Fin n), H)) :
    hilbertConv f g = 𝓕⁻ (hilbertProd (𝓕 f) (𝓕 g)) := by
  rfl

/-- Left-argument continuous `ℂ`-linear map `( · * g)`. -/
@[expose] noncomputable def hilbertConvLeftCLM (g : 𝓢(EuclideanSpace ℝ (Fin n), H)) :
    𝓢(EuclideanSpace ℝ (Fin n), H) →L[ℂ] 𝓢(EuclideanSpace ℝ (Fin n), ℂ) :=
  (FourierTransform.fourierInvCLM ℂ _).comp
    ((hilbertProdLeftCLM (𝓕 g)).comp (FourierTransform.fourierCLM ℂ _))

/-- Evaluation of `hilbertConvLeftCLM`. -/
@[simp]
theorem hilbertConvLeftCLM_apply (g f : 𝓢(EuclideanSpace ℝ (Fin n), H)) :
    hilbertConvLeftCLM g f = hilbertConv f g := by
  rfl

/-- Fourier transform of `hilbertConv f g` equals `hilbertProd (𝓕 f) (𝓕 g)`. -/
@[simp]
theorem fourier_hilbertConv (f g : 𝓢(EuclideanSpace ℝ (Fin n), H)) :
    𝓕 (hilbertConv f g) = hilbertProd (𝓕 f) (𝓕 g) := by
  rw [hilbertConv_def, FourierTransform.fourier_fourierInv_eq]

section CompleteConv

variable [CompleteSpace H]

/-- Pointwise integral formula `(f ⊙ g)(x) = ∫ y, f y • g (x - y)`. -/
@[simp, grind =]
theorem scalarVecConv_apply (f : 𝓢(EuclideanSpace ℝ (Fin n), ℂ))
    (g : 𝓢(EuclideanSpace ℝ (Fin n), H)) (x : EuclideanSpace ℝ (Fin n)) :
    scalarVecConv f g x = ∫ y, f y • g (x - y) := by
  rw [scalarVecConv_def, SchwartzMap.convolution_apply]
  rfl

/-- Alternate pointwise integral formula `(f ⊙ g)(x) = ∫ y, f (x - y) • g y`. -/
theorem scalarVecConv_apply' (f : 𝓢(EuclideanSpace ℝ (Fin n), ℂ))
    (g : 𝓢(EuclideanSpace ℝ (Fin n), H)) (x : EuclideanSpace ℝ (Fin n)) :
    scalarVecConv f g x = ∫ y, f (x - y) • g y := by
  rw [scalarVecConv_apply, ← MeasureTheory.integral_sub_left_eq_self (μ := volume) _ x]
  simp_rw [sub_sub_cancel]

/-- Fourier transform of `scalarVecConv f g` equals `𝓕 f ■ 𝓕 g`. -/
@[simp]
theorem fourier_scalarVecConv (f : 𝓢(EuclideanSpace ℝ (Fin n), ℂ))
    (g : 𝓢(EuclideanSpace ℝ (Fin n), H)) :
    𝓕 (scalarVecConv f g) = scalarVecMul (𝓕 f) (𝓕 g) := by
  ext ξ
  rw [scalarVecConv_def, SchwartzMap.fourier_convolution]
  simp

/-- Pointwise Fourier integral formula for `f ⋆[bilinInnerRev H] g`. -/
theorem fourier_bilinInnerRev_convolution_eq (f g : 𝓢(EuclideanSpace ℝ (Fin n), H))
    (ξ : EuclideanSpace ℝ (Fin n)) :
    𝓕 ((f : EuclideanSpace ℝ (Fin n) → H) ⋆[bilinInnerRev H] g) ξ =
      inner ℂ (𝓕 g (-ξ)) (𝓕 f ξ) := by
  rw [Real.fourier_bilin_convolution_eq_integral (bilinInnerRev H) f.integrable g.integrable ξ]
  have hf_int : Integrable (fun x ↦ 𝐞 (-inner ℝ x ξ) • f x) :=
    f.integrable.norm.mono'
      (((Real.continuous_fourierChar.comp (continuous_id.inner continuous_const).neg).smul
        f.continuous).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun x ↦ by simp [Circle.norm_smul])
  have hg_int : Integrable (fun y ↦ 𝐞 (-inner ℝ y (-ξ)) • g y) :=
    g.integrable.norm.mono'
      (((Real.continuous_fourierChar.comp (continuous_id.inner continuous_const).neg).smul
        g.continuous).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun y ↦ by simp [Circle.norm_smul])
  have hinner_swap :
      ∀ y x : EuclideanSpace ℝ (Fin n),
        𝐞 (-inner ℝ (y + x) ξ) • (bilinInnerRev H) (f x) (g y) =
          inner ℂ (𝐞 (-inner ℝ y (-ξ)) • g y) (𝐞 (-inner ℝ x ξ) • f x) := by
    intro y x
    rw [bilinInnerRev_apply, Circle.smul_def, Circle.smul_def, Circle.smul_def, smul_eq_mul,
      inner_smul_left, inner_smul_right, inner_neg_right, neg_neg]
    have hexp : ((𝐞 (-(inner ℝ y ξ + inner ℝ x ξ)) : Circle) : ℂ) =
        starRingEnd ℂ ((𝐞 (inner ℝ y ξ) : Circle) : ℂ) *
          ((𝐞 (-inner ℝ x ξ) : Circle) : ℂ) := by
      rw [Real.fourierChar_apply, Real.fourierChar_apply, Real.fourierChar_apply,
        ← Complex.exp_conj, ← Complex.exp_add]
      congr 1
      simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]
      push_cast
      ring
    rw [inner_add_left, hexp]
    ring
  simp_rw [hinner_swap]
  have hint_y : ∀ y : EuclideanSpace ℝ (Fin n),
      ∫ x, inner ℂ (𝐞 (-inner ℝ y (-ξ)) • g y) (𝐞 (-inner ℝ x ξ) • f x) =
        inner ℂ (𝐞 (-inner ℝ y (-ξ)) • g y) (∫ x, 𝐞 (-inner ℝ x ξ) • f x) := fun y ↦
    (innerSL ℂ (𝐞 (-inner ℝ y (-ξ)) • g y)).integral_comp_comm hf_int
  simp_rw [hint_y]
  have hflip :
      ∫ y, inner ℂ (𝐞 (-inner ℝ y (-ξ)) • g y) (∫ x, 𝐞 (-inner ℝ x ξ) • f x) =
        starRingEnd ℂ (∫ y, inner ℂ (∫ x, 𝐞 (-inner ℝ x ξ) • f x)
          (𝐞 (-inner ℝ y (-ξ)) • g y)) := by
    rw [← integral_conj]
    congr 1
    ext y
    exact (inner_conj_symm _ _).symm
  rw [hflip]
  have hint_eval :=
    (innerSL ℂ (∫ x, 𝐞 (-inner ℝ x ξ) • f x)).integral_comp_comm hg_int
  simp only [innerSL_apply_apply] at hint_eval
  rw [hint_eval, inner_conj_symm]
  simp only [SchwartzMap.fourier_coe, Real.fourier_eq]

/-- Pointwise integral formula `(f * g)(x) = ∫ y, inner ℂ (g (x - y)) (f y)`. -/
@[simp, grind =]
theorem hilbertConv_apply (f g : 𝓢(EuclideanSpace ℝ (Fin n), H))
    (x : EuclideanSpace ℝ (Fin n)) :
    hilbertConv f g x = ∫ y, inner ℂ (g (x - y)) (f y) := by
  have hcont : Continuous ((f : EuclideanSpace ℝ (Fin n) → H) ⋆[bilinInnerRev H] g) := by
    refine BddAbove.continuous_convolution_right_of_integrable (bilinInnerRev H) ?_
      f.integrable g.continuous
    exact ⟨SchwartzMap.seminorm ℝ 0 0 g, fun _ ⟨y, hy⟩ ↦ hy ▸ SchwartzMap.norm_le_seminorm ℝ g y⟩
  have hint1 : Integrable ((f : EuclideanSpace ℝ (Fin n) → H) ⋆[bilinInnerRev H] g) :=
    f.integrable.integrable_convolution (bilinInnerRev H) g.integrable
  have hEq : 𝓕 ((f : EuclideanSpace ℝ (Fin n) → H) ⋆[bilinInnerRev H] g) =
      fun ξ ↦ hilbertProd (𝓕 f) (𝓕 g) ξ := by
    ext1 ξ
    rw [fourier_bilinInnerRev_convolution_eq, hilbertProd_apply, SchwartzMap.fourier_coe]
  have hint2 : Integrable (𝓕 ((f : EuclideanSpace ℝ (Fin n) → H) ⋆[bilinInnerRev H] g)) := by
    rw [hEq]
    exact (hilbertProd (𝓕 f) (𝓕 g)).integrable
  calc hilbertConv f g x
      = 𝓕⁻ (hilbertProd (𝓕 f) (𝓕 g)) x := rfl
    _ = 𝓕⁻ (𝓕 ((f : EuclideanSpace ℝ (Fin n) → H) ⋆[bilinInnerRev H] g)) x := by
        rw [SchwartzMap.fourierInv_coe, Real.fourierInv_eq, Real.fourierInv_eq]
        refine integral_congr_ae (Filter.Eventually.of_forall fun ξ ↦ ?_)
        rw [hEq]
    _ = ((f : EuclideanSpace ℝ (Fin n) → H) ⋆[bilinInnerRev H] g) x :=
        congrFun (hcont.fourierInv_fourier_eq hint1 hint2) x
    _ = ∫ y, inner ℂ (g (x - y)) (f y) := rfl

end CompleteConv

end Operations

section Distributions

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Tensor product Schwartz function `(φ ⊗ v)(x) = φ x • v`. -/
@[expose] noncomputable def tensorVec (φ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) (v : H) :
    𝓢(EuclideanSpace ℝ (Fin n), H) :=
  φ.postcompCLM (ContinuousLinearMap.toSpanSingleton ℂ v)

/-- Pointwise evaluation of `tensorVec`. -/
@[simp, grind =]
theorem tensorVec_apply (φ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) (v : H)
    (x : EuclideanSpace ℝ (Fin n)) :
    tensorVec φ v x = φ x • v := by
  rfl

/-- `tensorVec · v` as a continuous `ℂ`-linear map `𝓢(E, ℂ) →L[ℂ] 𝓢(E, H)`. -/
@[expose] noncomputable def tensorVecCLM (n : ℕ) (v : H) :
    𝓢(EuclideanSpace ℝ (Fin n), ℂ) →L[ℂ] 𝓢(EuclideanSpace ℝ (Fin n), H) :=
  SchwartzMap.postcompCLM (𝕜 := ℂ) (E := EuclideanSpace ℝ (Fin n))
    (ContinuousLinearMap.toSpanSingleton ℂ v)

/-- Evaluation of `tensorVecCLM`. -/
@[simp]
theorem tensorVecCLM_apply (v : H) (φ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) :
    tensorVecCLM n v φ = tensorVec φ v := by
  rfl

/-- Orthogonal projection `v ↦ inner ℂ u v` composed with a Schwartz function. -/
@[expose] noncomputable def innerProj (u : H) (φ : 𝓢(EuclideanSpace ℝ (Fin n), H)) :
    𝓢(EuclideanSpace ℝ (Fin n), ℂ) :=
  φ.postcompCLM (innerSL ℂ u)

/-- Pointwise evaluation of `innerProj`. -/
@[simp, grind =]
theorem innerProj_apply (u : H) (φ : 𝓢(EuclideanSpace ℝ (Fin n), H))
    (x : EuclideanSpace ℝ (Fin n)) :
    innerProj u φ x = inner ℂ u (φ x) := by
  rfl

/-- Orthogonality of `Λ ∈ S_H'` to `v ∈ H`: `Λ (φ • v) = 0` for all `φ ∈ S_ℂ`. -/
@[expose] def IsOrthoTo (Λ : SchwartzDual n H) (v : H) : Prop :=
  ∀ φ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ), Λ (tensorVec φ v) = 0

/-- Definitional unfolding of `IsOrthoTo`. -/
theorem isOrthoTo_iff (Λ : SchwartzDual n H) (v : H) :
    IsOrthoTo Λ v ↔ ∀ φ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ), Λ (tensorVec φ v) = 0 := by
  rfl

/-- Vector-valued Dirac delta distribution `δ_y^v` acting by `φ ↦ inner ℂ v (φ y)`. -/
@[expose] noncomputable def deltaVec (y : EuclideanSpace ℝ (Fin n)) (v : H) : SchwartzDual n H :=
  SchwartzMap.mkCLMtoNormedSpace (fun φ ↦ inner ℂ v (φ y))
    (fun φ₁ φ₂ ↦ by simp [inner_add_right])
    (fun c φ ↦ by simp [inner_smul_right])
    (by
      refine ⟨{(0, 0)}, ‖v‖, norm_nonneg v, fun φ ↦ ?_⟩
      simp only [Finset.sup_singleton]
      exact (norm_inner_le_norm v (φ y)).trans
        (mul_le_mul_of_nonneg_left (SchwartzMap.norm_le_seminorm ℂ φ y) (norm_nonneg v)))

/-- Evaluation of `deltaVec y v` on `φ`. -/
@[simp, grind =]
theorem deltaVec_apply (y : EuclideanSpace ℝ (Fin n)) (v : H)
    (φ : 𝓢(EuclideanSpace ℝ (Fin n), H)) :
    deltaVec y v φ = inner ℂ v (φ y) := by
  rfl

/-- Vector-valued Dirac delta `δ_y^k` associated with orthonormal basis vector `e k`. -/
@[expose] noncomputable def deltaCoord (e : HilbertBasis ℕ ℂ H) (y : EuclideanSpace ℝ (Fin n))
    (k : ℕ) : SchwartzDual n H :=
  deltaVec y (e k)

/-- Evaluation of `deltaCoord e y k`. -/
@[simp, grind =]
theorem deltaCoord_apply (e : HilbertBasis ℕ ℂ H) (y : EuclideanSpace ℝ (Fin n)) (k : ℕ)
    (φ : 𝓢(EuclideanSpace ℝ (Fin n), H)) :
    deltaCoord e y k φ = inner ℂ (e k) (φ y) := by
  rfl

/-- Constant vector `u ∈ H` viewed as a tempered distribution `φ ↦ ∫ x, inner ℂ u (φ x)`. -/
noncomputable def constDist (u : H) : SchwartzDual n H :=
  (SchwartzMap.integralCLM ℂ (volume : Measure (EuclideanSpace ℝ (Fin n)))).comp
    (SchwartzMap.postcompCLM (𝕜 := ℂ) (E := EuclideanSpace ℝ (Fin n)) (innerSL ℂ u))

/-- Evaluation of `constDist u` on `φ`. -/
@[simp, grind =]
theorem constDist_apply (u : H) (φ : 𝓢(EuclideanSpace ℝ (Fin n), H)) :
    constDist u φ = ∫ x, inner ℂ u (φ x) := by
  rfl

/-- Canonical embedding `S_H ↪ S_H'` sending `f` to `φ ↦ ∫ x, inner ℂ (f x) (φ x)`. -/
@[expose] noncomputable def embedSchwartz (f : 𝓢(EuclideanSpace ℝ (Fin n), H)) : SchwartzDual n H :=
  SchwartzMap.mkCLMtoNormedSpace (fun φ ↦ ∫ x, inner ℂ (f x) (φ x))
    (fun φ₁ φ₂ ↦ by
      have h₁ : Integrable (fun x ↦ inner ℂ (f x) (φ₁ x)) :=
        (SchwartzMap.pairing (bilinInnerRev H) φ₁ f).integrable
      have h₂ : Integrable (fun x ↦ inner ℂ (f x) (φ₂ x)) :=
        (SchwartzMap.pairing (bilinInnerRev H) φ₂ f).integrable
      simp only [add_apply, inner_add_right]
      exact integral_add h₁ h₂)
    (fun c φ ↦ by
      simp only [smul_apply, smul_eq_mul, inner_smul_right, RingHom.id_apply]
      exact integral_const_mul c _)
    (by
      refine ⟨{(0, 0)}, ∫ x, ‖f x‖, integral_nonneg (fun _ ↦ norm_nonneg _), fun φ ↦ ?_⟩
      simp only [Finset.sup_singleton]
      calc ‖∫ x, inner ℂ (f x) (φ x)‖
          ≤ ∫ x, ‖inner ℂ (f x) (φ x)‖ := norm_integral_le_integral_norm _
        _ ≤ ∫ x, ‖f x‖ * (SchwartzMap.seminorm ℂ 0 0 φ) := by
            refine integral_mono_of_nonneg (Filter.Eventually.of_forall (fun _ ↦ norm_nonneg _))
              (f.integrable.norm.mul_const _) (Filter.Eventually.of_forall (fun x ↦ ?_))
            refine (norm_inner_le_norm (f x) (φ x)).trans ?_
            exact mul_le_mul_of_nonneg_left (SchwartzMap.norm_le_seminorm ℂ φ x) (norm_nonneg _)
        _ = (∫ x, ‖f x‖) * (SchwartzMap.seminorm ℂ 0 0 φ) := integral_mul_const _ _)

/-- Evaluation of `embedSchwartz f` on `φ`. -/
@[simp, grind =]
theorem embedSchwartz_apply (f φ : 𝓢(EuclideanSpace ℝ (Fin n), H)) :
    embedSchwartz f φ = ∫ x, inner ℂ (f x) (φ x) := by
  rfl

/-- Distributional Fourier transform on `S_H'` extending `𝓕` on `S_H`: `Λ ↦ Λ ∘ 𝓕⁻`. -/
noncomputable def distFourier (Λ : SchwartzDual n H) : SchwartzDual n H :=
  Λ.comp (FourierTransform.fourierInvCLM ℂ _)

/-- Evaluation of `distFourier`. -/
@[simp, grind =]
theorem distFourier_apply (Λ : SchwartzDual n H) (φ : 𝓢(EuclideanSpace ℝ (Fin n), H)) :
    distFourier Λ φ = Λ (𝓕⁻ φ) := by
  rfl

/-- Distributional inverse Fourier transform on `S_H'` extending `𝓕⁻`: `Λ ↦ Λ ∘ 𝓕`. -/
noncomputable def distFourierInv (Λ : SchwartzDual n H) : SchwartzDual n H :=
  Λ.comp (FourierTransform.fourierCLM ℂ _)

/-- Evaluation of `distFourierInv`. -/
@[simp, grind =]
theorem distFourierInv_apply (Λ : SchwartzDual n H) (φ : 𝓢(EuclideanSpace ℝ (Fin n), H)) :
    distFourierInv Λ φ = Λ (𝓕 φ) := by
  rfl

/-- `distFourier` and `distFourierInv` are mutual inverses. -/
@[simp]
theorem distFourier_distFourierInv [CompleteSpace H] (Λ : SchwartzDual n H) :
    distFourier (distFourierInv Λ) = Λ := by
  ext φ
  simp

/-- `distFourierInv` and `distFourier` are mutual inverses. -/
@[simp]
theorem distFourierInv_distFourier [CompleteSpace H] (Λ : SchwartzDual n H) :
    distFourierInv (distFourier Λ) = Λ := by
  ext φ
  simp

/-- Distributional reflection `Λ ↦ Λ ∘ reflectCLM`. -/
noncomputable def distReflect (Λ : SchwartzDual n H) : SchwartzDual n H :=
  Λ.comp (reflectCLM _ H)

/-- Evaluation of `distReflect`. -/
@[simp, grind =]
theorem distReflect_apply (Λ : SchwartzDual n H) (φ : 𝓢(EuclideanSpace ℝ (Fin n), H)) :
    distReflect Λ φ = Λ (reflectCLM _ H φ) := by
  rfl

/-- Distributional triple convolution `((Λ ⧆ g) ⊛ h)(φ) = Λ ((φ * \tilde h) ⊙ \tilde g)`. -/
@[expose] noncomputable def distTripleConv (Λ : SchwartzDual n H)
    (g h : 𝓢(EuclideanSpace ℝ (Fin n), H)) : SchwartzDual n H :=
  Λ.comp ((scalarVecConvLeftCLM (reflectCLM _ H g)).comp
    (hilbertConvLeftCLM (reflectCLM _ H h)))

/-- Evaluation of `distTripleConv`. -/
@[simp, grind =]
theorem distTripleConv_apply (Λ : SchwartzDual n H)
    (g h φ : 𝓢(EuclideanSpace ℝ (Fin n), H)) :
    distTripleConv Λ g h φ =
      Λ (scalarVecConv (hilbertConv φ (reflectCLM _ H h)) (reflectCLM _ H g)) := by
  rfl

/-- Distributional triple product `((Λ ■ g) ⊗ h)(φ) = Λ ((φ × \tilde h) ■ \tilde g)`. -/
noncomputable def distTripleProd (Λ : SchwartzDual n H)
    (g h : 𝓢(EuclideanSpace ℝ (Fin n), H)) : SchwartzDual n H :=
  Λ.comp ((scalarVecMulLeftCLM (reflectCLM _ H g)).comp
    (hilbertProdLeftCLM (reflectCLM _ H h)))

/-- Evaluation of `distTripleProd`. -/
@[simp, grind =]
theorem distTripleProd_apply (Λ : SchwartzDual n H)
    (g h φ : 𝓢(EuclideanSpace ℝ (Fin n), H)) :
    distTripleProd Λ g h φ =
      Λ (scalarVecMul (hilbertProd φ (reflectCLM _ H h)) (reflectCLM _ H g)) := by
  simp [distTripleProd]

end Distributions

end ContinuousDefs

/-! ### Discrete `L¹(ZMod n, H)` Operations -/

section DiscreteBasicDefs

/-- Constant vector-valued function `1_v` on `ZMod n`. -/
@[expose] def discConst {n : ℕ} {H : Type*} (v : H) : ZMod n → H :=
  fun _ ↦ v

/-- Discrete Kronecker vector delta `δ_j^v` supported at `j ∈ ZMod n`. -/
def discDelta {n : ℕ} {H : Type*} [Zero H] [DecidableEq (ZMod n)] (j : ZMod n) (v : H) :
    ZMod n → H :=
  fun l ↦ if l = j then v else 0

/-- Discrete pointwise scalar-vector multiplication `(a ■ b)(l) = a l • b l`. -/
def discScalarMul {n : ℕ} {H : Type*} [SMul ℂ H] (a : ZMod n → ℂ) (b : ZMod n → H)
    (l : ZMod n) : H :=
  a l • b l

@[simp, grind =]
theorem discConst_apply {n : ℕ} {H : Type*} (v : H) (l : ZMod n) :
    (discConst v : ZMod n → H) l = v := by
  rfl

@[simp, grind =]
theorem discDelta_apply {n : ℕ} {H : Type*} [Zero H] [DecidableEq (ZMod n)]
    (j l : ZMod n) (v : H) :
    discDelta j v l = if l = j then v else 0 := by
  rfl

@[simp, grind =]
theorem discScalarMul_apply {n : ℕ} {H : Type*} [SMul ℂ H] (a : ZMod n → ℂ) (b : ZMod n → H)
    (l : ZMod n) :
    discScalarMul a b l = a l • b l := by
  rfl

end DiscreteBasicDefs

section DiscreteInnerDefs

variable {n : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Discrete reflected product `(a × b)(l) = inner ℂ (b (-l)) (a l)`. -/
noncomputable def discProd (a b : ZMod n → H) (l : ZMod n) : ℂ :=
  inner ℂ (b (-l)) (a l)

/-- Discrete orthogonality `a ⊥ u`: `inner ℂ u (a j) = 0` for all `j ∈ ZMod n`. -/
@[expose] def DiscOrthoTo (a : ZMod n → H) (u : H) : Prop :=
  ∀ j : ZMod n, inner ℂ u (a j) = 0

@[simp, grind =]
theorem discProd_apply (a b : ZMod n → H) (l : ZMod n) :
    discProd a b l = inner ℂ (b (-l)) (a l) := by
  rfl

end DiscreteInnerDefs

section DiscreteDefs

variable {n : ℕ} [NeZero n] {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Discrete vector-valued convolution `(a * b)(l) = ∑ j, inner ℂ (b (l - j)) (a j)`. -/
noncomputable def discConv (a b : ZMod n → H) (l : ZMod n) : ℂ :=
  ∑ j : ZMod n, inner ℂ (b (l - j)) (a j)

/-- Discrete scalar-vector convolution `(a ⊙ b)(l) = ∑ j, a j • b (l - j)`. -/
def discScalarConv (a : ZMod n → ℂ) (b : ZMod n → H) (l : ZMod n) : H :=
  ∑ j : ZMod n, a j • b (l - j)

/-- Sum `E[a] = ∑ j, a j` of a function on `ZMod n`. -/
@[expose] def discSum (a : ZMod n → H) : H :=
  ∑ j : ZMod n, a j

/-- Scalar discrete convolution `(a * b)(l) = ∑ j, a j * b (l - j)` on `ZMod n → ℂ`. -/
def discScalarSelfConv (a b : ZMod n → ℂ) (l : ZMod n) : ℂ :=
  ∑ j : ZMod n, a j * b (l - j)

@[simp, grind =]
theorem discConv_apply (a b : ZMod n → H) (l : ZMod n) :
    discConv a b l = ∑ j : ZMod n, inner ℂ (b (l - j)) (a j) := by
  rfl

@[simp, grind =]
theorem discScalarConv_apply (a : ZMod n → ℂ) (b : ZMod n → H) (l : ZMod n) :
    discScalarConv a b l = ∑ j : ZMod n, a j • b (l - j) := by
  rfl

@[simp, grind =]
theorem discScalarSelfConv_apply (a b : ZMod n → ℂ) (l : ZMod n) :
    discScalarSelfConv a b l = ∑ j : ZMod n, a j * b (l - j) := by
  rfl

end DiscreteDefs

end Papers.arxiv_2610_36957
