module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elad Parnes, Nir Barnea, "Improving the
   accuracy of the Lorentz Integral Transform method using complex kernels", arXiv:2609.05887
   (v1), https://arxiv.org/abs/2609.05887v1. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import TauCeti.MeasureTheory.Function.BoundedBorel

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.Basic
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Integral-Transform Kernels for the Lorentz Integral Transform Method

Defines the three integral-transform kernels studied in the complex-kernel Lorentz integral
transform (LIT) method: the Lorentzian kernel `litKernel`, the complex Stieltjes kernel
`csKernel`, and the double-pole kernel `doublePoleKernel`, together with their bounded Borel
symbols for spectral functional calculus, algebraic and symmetry properties, derivative
relations, integrability, exact total integrals, and non-evenness witnesses.

## Main declarations

- `litKernel`, `csKernel`, `doublePoleKernel`: the three kernels as functions of `(ω, σ, Γ)`.
- `litKernel_eq_factorization`: complex factorization `1 / ((ω - σ - iΓ)(ω - σ + iΓ))`.
- `im_csKernel_eq_litKernel`, `re_csKernel_eq`: real and imaginary parts of `csKernel`.
- `hasDerivAt_doublePoleKernel`: width-derivative identity
  `K₂(ω; σ, Γ) = i ∂/∂Γ [Γ K_CS(ω; σ, Γ)]`.
- `re_doublePoleKernel_eq`, `im_doublePoleKernel_eq`, `re_doublePoleKernel_lt_litKernel`,
  `re_doublePoleKernel_neg_of_gt`: peak height, narrower core, and negative side lobes of `K₂`.
- `integrable_litKernel`, `integral_litKernel`, `integrable_doublePoleKernel`,
  `integral_doublePoleKernel_eq_zero`, `memLp_csKernel`: `L¹`/`L²` properties and total integrals.
- `litKernelSymbol`, `csKernelSymbol`, `doublePoleKernelSymbol`: bounded Borel symbols for
  spectral integration against self-adjoint Hamiltonians.
- `csKernel_not_even_witness`, `doublePoleKernel_not_even_witness`: explicit witnesses showing
  that `K_CS` and `K₂` are not even in `ω - σ`.

## Source correspondence

Formalizes Sections II.B–II.D and Table I (`PRC_Fable_8.tex`, `arXiv:2609.05887v1`), including
Eq. (5), the kernel shape and integral properties in Section II.C, and the kernel integrability
properties used in Section II.D.

## Formalization Notes

Documents via `csKernel_not_even_witness` and `doublePoleKernel_not_even_witness` that `K_CS`
and `K₂` do not satisfy `K(ω; σ, Γ) = K(σ - ω; 0, Γ)` (see `README.md#formalization-notes`).
-/

public section

noncomputable section

open Complex MeasureTheory Filter Set Topology
open scoped Real ENNReal

namespace Papers.arxiv_2609_05887

/-! ### Kernel definitions and basic API -/

/-- The Lorentzian integral-transform kernel
`K_LIT(ω; σ, Γ) = 1 / ((ω - σ) ^ 2 + Γ ^ 2)`. -/
def litKernel (ω σ Γ : ℝ) : ℝ :=
  ((ω - σ) ^ 2 + Γ ^ 2)⁻¹

/-- Defining formula for `litKernel`. -/
theorem litKernel_def (ω σ Γ : ℝ) :
    litKernel ω σ Γ = ((ω - σ) ^ 2 + Γ ^ 2)⁻¹ := by
  rfl

/-- The complex Stieltjes integral-transform kernel
`K_CS(ω; σ, Γ) = -(1 / Γ) * (1 / (ω - σ + i Γ))`. -/
def csKernel (ω σ Γ : ℝ) : ℂ :=
  -((Γ : ℂ)⁻¹) * (((ω - σ : ℝ) : ℂ) + I * (Γ : ℂ))⁻¹

/-- Defining formula for `csKernel`. -/
theorem csKernel_def (ω σ Γ : ℝ) :
    csKernel ω σ Γ = -((Γ : ℂ)⁻¹) * (((ω - σ : ℝ) : ℂ) + I * (Γ : ℂ))⁻¹ := by
  rfl

/-- The double-pole integral-transform kernel
`K₂(ω; σ, Γ) = -1 / (ω - σ + i Γ) ^ 2`. -/
def doublePoleKernel (ω σ Γ : ℝ) : ℂ :=
  -((((ω - σ : ℝ) : ℂ) + I * (Γ : ℂ)) ^ 2)⁻¹

/-- Defining formula for `doublePoleKernel`. -/
theorem doublePoleKernel_def (ω σ Γ : ℝ) :
    doublePoleKernel ω σ Γ = -((((ω - σ : ℝ) : ℂ) + I * (Γ : ℂ)) ^ 2)⁻¹ := by
  rfl

/-! ### Non-vanishing denominators and complex algebraic identities -/

/-- For `Γ ≠ 0`, the denominator `(ω - σ) + i Γ` is nonzero. -/
theorem sub_add_I_mul_ne_zero (ω σ : ℝ) {Γ : ℝ} (hΓ : Γ ≠ 0) :
    (((ω - σ : ℝ) : ℂ) + I * (Γ : ℂ)) ≠ 0 := by
  intro h
  have him := congrArg Complex.im h
  simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
    Complex.ofReal_re, zero_mul, one_mul, zero_add, Complex.zero_im] at him
  exact hΓ him

/-- For `Γ ≠ 0`, the conjugate denominator `(ω - σ) - i Γ` is nonzero. -/
theorem sub_sub_I_mul_ne_zero (ω σ : ℝ) {Γ : ℝ} (hΓ : Γ ≠ 0) :
    (((ω - σ : ℝ) : ℂ) - I * (Γ : ℂ)) ≠ 0 := by
  intro h
  have him := congrArg Complex.im h
  simp only [Complex.sub_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
    Complex.ofReal_re, zero_mul, one_mul, zero_add, zero_sub, neg_eq_zero,
    Complex.zero_im] at him
  exact hΓ him

/-- Complex factorization of the Lorentzian kernel:
`K_LIT(ω; σ, Γ) = 1 / ((ω - σ - i Γ)(ω - σ + i Γ))`. -/
theorem litKernel_eq_factorization (ω σ Γ : ℝ) :
    (litKernel ω σ Γ : ℂ) =
      ((((ω - σ : ℝ) : ℂ) - I * (Γ : ℂ)) * (((ω - σ : ℝ) : ℂ) + I * (Γ : ℂ)))⁻¹ := by
  rw [litKernel_def]
  push_cast
  congr 1
  ring_nf
  rw [I_sq]
  ring

/-- Translation invariance of `litKernel`: it depends only on `ω - σ`. -/
theorem litKernel_shift (ω σ Γ : ℝ) :
    litKernel ω σ Γ = litKernel (ω - σ) 0 Γ := by
  simp [litKernel_def]

/-- Translation invariance of `csKernel`: it depends only on `ω - σ`. -/
theorem csKernel_shift (ω σ Γ : ℝ) :
    csKernel ω σ Γ = csKernel (ω - σ) 0 Γ := by
  simp [csKernel_def]

/-- Translation invariance of `doublePoleKernel`: it depends only on `ω - σ`. -/
theorem doublePoleKernel_shift (ω σ Γ : ℝ) :
    doublePoleKernel ω σ Γ = doublePoleKernel (ω - σ) 0 Γ := by
  simp [doublePoleKernel_def]

/-- Positivity of `litKernel` when `Γ ≠ 0`. -/
theorem litKernel_pos (ω σ : ℝ) {Γ : ℝ} (hΓ : Γ ≠ 0) :
    0 < litKernel ω σ Γ := by
  rw [litKernel_def]
  exact inv_pos.2 (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero hΓ))

/-- Even symmetry of `litKernel` about `ω = σ`. -/
theorem litKernel_symm (ω σ Γ : ℝ) :
    litKernel (2 * σ - ω) σ Γ = litKernel ω σ Γ := by
  simp only [litKernel_def]
  congr 1
  ring

/-- Peak value of `litKernel` at `ω = σ` is `1 / Γ ^ 2`. -/
@[simp]
theorem litKernel_peak (σ Γ : ℝ) :
    litKernel σ σ Γ = (Γ ^ 2)⁻¹ := by
  simp [litKernel_def]

/-- Upper bound `litKernel ω σ Γ ≤ (Γ ^ 2)⁻¹` for `Γ ≠ 0`. -/
theorem litKernel_le_peak (ω σ : ℝ) {Γ : ℝ} (hΓ : Γ ≠ 0) :
    litKernel ω σ Γ ≤ (Γ ^ 2)⁻¹ := by
  rw [litKernel_def]
  exact inv_anti₀ (sq_pos_of_ne_zero hΓ) (le_add_of_nonneg_left (sq_nonneg _))

/-- Explicit Cartesian decomposition of `(x + i Γ)⁻¹` for real `x, Γ`. -/
private lemma inv_ofReal_add_I_mul (x Γ : ℝ) :
    ((x : ℂ) + I * (Γ : ℂ))⁻¹ =
      (((x : ℂ) - I * (Γ : ℂ)) / ((x ^ 2 + Γ ^ 2 : ℝ) : ℂ)) := by
  by_cases h : (x : ℂ) + I * (Γ : ℂ) = 0
  · have hre := congrArg Complex.re h
    have him := congrArg Complex.im h
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.ofReal_im, zero_mul, mul_zero, sub_self, add_zero, Complex.zero_re] at hre
    simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, zero_mul, one_mul, zero_add, Complex.zero_im] at him
    simp [hre, him]
  · have hden : ((x ^ 2 + Γ ^ 2 : ℝ) : ℂ) ≠ 0 := by
      intro h0
      have hreal : x ^ 2 + Γ ^ 2 = 0 := by exact_mod_cast h0
      have hx : x = 0 := by nlinarith [sq_nonneg x, sq_nonneg Γ]
      have hΓ : Γ = 0 := by nlinarith [sq_nonneg x, sq_nonneg Γ]
      exact h (by simp [hx, hΓ])
    rw [eq_div_iff hden, inv_mul_eq_iff_eq_mul₀ h]
    push_cast
    ring_nf
    rw [I_sq]
    ring

private lemma csKernel_cartesian (ω σ : ℝ) {Γ : ℝ} (hΓ : Γ ≠ 0) :
    csKernel ω σ Γ =
      ((-(ω - σ) / (Γ * ((ω - σ) ^ 2 + Γ ^ 2)) : ℝ) : ℂ) +
        I * ((((ω - σ) ^ 2 + Γ ^ 2)⁻¹ : ℝ) : ℂ) := by
  rw [csKernel_def, inv_ofReal_add_I_mul]
  have hΓc : (Γ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hΓ
  have hden : ((((ω - σ) ^ 2 + Γ ^ 2 : ℝ) : ℂ)) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (ne_of_gt (add_pos_of_nonneg_of_pos (sq_nonneg _)
      (sq_pos_of_ne_zero hΓ)))
  push_cast
  field_simp [hΓc, hden]
  ring

/-- The imaginary part of `csKernel` reproduces `litKernel` exactly (when `Γ ≠ 0`). -/
theorem im_csKernel_eq_litKernel (ω σ : ℝ) {Γ : ℝ} (hΓ : Γ ≠ 0) :
    (csKernel ω σ Γ).im = litKernel ω σ Γ := by
  rw [csKernel_cartesian ω σ hΓ, litKernel_def]
  simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
    Complex.ofReal_re, zero_mul, one_mul, zero_add]

/-- The real part of `csKernel` is `-((ω - σ) / Γ) * K_LIT(ω; σ, Γ)`. -/
theorem re_csKernel_eq (ω σ : ℝ) {Γ : ℝ} (hΓ : Γ ≠ 0) :
    (csKernel ω σ Γ).re = -((ω - σ) / Γ) * litKernel ω σ Γ := by
  rw [csKernel_cartesian ω σ hΓ, litKernel_def]
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
    Complex.ofReal_im, zero_mul, mul_zero, sub_self, add_zero]
  have hden : (ω - σ) ^ 2 + Γ ^ 2 ≠ 0 :=
    ne_of_gt (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero hΓ))
  field_simp [hΓ, hden]

/-- Antisymmetry of the real part of `csKernel` about `ω = σ`. -/
theorem re_csKernel_antisymm (ω σ : ℝ) {Γ : ℝ} (hΓ : Γ ≠ 0) :
    (csKernel (2 * σ - ω) σ Γ).re = -(csKernel ω σ Γ).re := by
  rw [re_csKernel_eq _ _ hΓ, re_csKernel_eq _ _ hΓ, litKernel_symm]
  ring

/-- Norm of `csKernel`: `‖K_CS(ω; σ, Γ)‖ = (|Γ| * √((ω - σ) ^ 2 + Γ ^ 2))⁻¹`. -/
theorem norm_csKernel (ω σ Γ : ℝ) :
    ‖csKernel ω σ Γ‖ = (|Γ| * √((ω - σ) ^ 2 + Γ ^ 2))⁻¹ := by
  rw [csKernel_def, norm_mul, norm_neg, norm_inv, Complex.norm_real, Real.norm_eq_abs,
    norm_inv, mul_inv]
  congr 2
  rw [Complex.norm_def, Complex.normSq_apply]
  simp [sq]

/-- Uniform pointwise norm bound `‖K_CS(ω; σ, Γ)‖ ≤ (Γ ^ 2)⁻¹` for `Γ ≠ 0`. -/
theorem norm_csKernel_le (ω σ : ℝ) {Γ : ℝ} (hΓ : Γ ≠ 0) :
    ‖csKernel ω σ Γ‖ ≤ (Γ ^ 2)⁻¹ := by
  rw [norm_csKernel]
  have habs : 0 < |Γ| := abs_pos.2 hΓ
  have hsq : |Γ| ≤ √((ω - σ) ^ 2 + Γ ^ 2) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (le_add_of_nonneg_left (sq_nonneg _))
  have hmul : Γ ^ 2 ≤ |Γ| * √((ω - σ) ^ 2 + Γ ^ 2) := by
    calc Γ ^ 2 = |Γ| * |Γ| := by rw [← sq_abs, sq]
      _ ≤ |Γ| * √((ω - σ) ^ 2 + Γ ^ 2) := mul_le_mul_of_nonneg_left hsq habs.le
  exact inv_anti₀ (sq_pos_of_ne_zero hΓ) hmul

/-! ### Double-pole kernel: width derivative, real/imaginary parts, and side lobes -/

/-- Width-derivative identity: `K₂(ω; σ, Γ) = i ∂/∂Γ [Γ K_CS(ω; σ, Γ)]` for `Γ ≠ 0`. -/
theorem hasDerivAt_doublePoleKernel (ω σ : ℝ) {Γ : ℝ} (hΓ : Γ ≠ 0) :
    HasDerivAt (fun γ : ℝ ↦ I * ((γ : ℂ) * csKernel ω σ γ)) (doublePoleKernel ω σ Γ) Γ := by
  have h_eq : (fun γ : ℝ ↦ I * ((γ : ℂ) * csKernel ω σ γ)) =ᶠ[𝓝 Γ]
      (fun γ : ℝ ↦ -I * (((ω - σ : ℝ) : ℂ) + I * (γ : ℂ))⁻¹) := by
    filter_upwards [eventually_ne_nhds hΓ] with γ hγ
    rw [csKernel_def]
    have hγc : (γ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hγ
    field_simp [hγc]
  refine HasDerivAt.congr_of_eventuallyEq ?_ h_eq
  have hlin : HasDerivAt (fun γ : ℝ ↦ ((ω - σ : ℝ) : ℂ) + I * (γ : ℂ)) I Γ := by
    have h1 : HasDerivAt (fun γ : ℝ ↦ (γ : ℂ)) 1 Γ := Complex.ofRealCLM.hasDerivAt
    have h2 : HasDerivAt (fun γ : ℝ ↦ I * (γ : ℂ)) (I * 1) Γ := h1.const_mul I
    have h3 : HasDerivAt (fun γ : ℝ ↦ ((ω - σ : ℝ) : ℂ) + I * (γ : ℂ)) (0 + I * 1) Γ :=
      (hasDerivAt_const Γ ((ω - σ : ℝ) : ℂ)).add h2
    rwa [zero_add, mul_one] at h3
  have hinv := hlin.inv (sub_add_I_mul_ne_zero ω σ hΓ)
  have hmul := hinv.const_mul (-I)
  convert hmul using 1
  rw [doublePoleKernel_def]
  have hI : -I * (-I) = (-1 : ℂ) := by
    calc -I * (-I) = I * I := by ring
      _ = -1 := by rw [← sq, I_sq]
  calc -((((ω - σ : ℝ) : ℂ) + I * (Γ : ℂ)) ^ 2)⁻¹
      = (-1 : ℂ) * ((((ω - σ : ℝ) : ℂ) + I * (Γ : ℂ)) ^ 2)⁻¹ := by ring
    _ = (-I * (-I)) * ((((ω - σ : ℝ) : ℂ) + I * (Γ : ℂ)) ^ 2)⁻¹ := by rw [hI]
    _ = -I * (-I / (((ω - σ : ℝ) : ℂ) + I * (Γ : ℂ)) ^ 2) := by ring

private lemma doublePoleKernel_cartesian (ω σ : ℝ) {Γ : ℝ} (hΓ : Γ ≠ 0) :
    doublePoleKernel ω σ Γ =
      (((Γ ^ 2 - (ω - σ) ^ 2) / ((ω - σ) ^ 2 + Γ ^ 2) ^ 2 : ℝ) : ℂ) +
        I * (((2 * Γ * (ω - σ)) / ((ω - σ) ^ 2 + Γ ^ 2) ^ 2 : ℝ) : ℂ) := by
  rw [doublePoleKernel_def, ← inv_pow, inv_ofReal_add_I_mul]
  have hden : ((((ω - σ) ^ 2 + Γ ^ 2 : ℝ) : ℂ)) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (ne_of_gt (add_pos_of_nonneg_of_pos (sq_nonneg _)
      (sq_pos_of_ne_zero hΓ)))
  push_cast
  field_simp [hden]
  ring_nf
  rw [I_sq]
  ring

/-- Exact real part of `doublePoleKernel`:
`Re K₂(ω; σ, Γ) = (Γ ^ 2 - (ω - σ) ^ 2) / ((ω - σ) ^ 2 + Γ ^ 2) ^ 2`. -/
theorem re_doublePoleKernel_eq (ω σ : ℝ) {Γ : ℝ} (hΓ : Γ ≠ 0) :
    (doublePoleKernel ω σ Γ).re =
      (Γ ^ 2 - (ω - σ) ^ 2) / ((ω - σ) ^ 2 + Γ ^ 2) ^ 2 := by
  rw [doublePoleKernel_cartesian ω σ hΓ]
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
    Complex.ofReal_im, zero_mul, mul_zero, sub_self, add_zero]

/-- Exact imaginary part of `doublePoleKernel`:
`Im K₂(ω; σ, Γ) = 2 Γ (ω - σ) / ((ω - σ) ^ 2 + Γ ^ 2) ^ 2`. -/
theorem im_doublePoleKernel_eq (ω σ : ℝ) {Γ : ℝ} (hΓ : Γ ≠ 0) :
    (doublePoleKernel ω σ Γ).im =
      (2 * Γ * (ω - σ)) / ((ω - σ) ^ 2 + Γ ^ 2) ^ 2 := by
  rw [doublePoleKernel_cartesian ω σ hΓ]
  simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
    Complex.ofReal_re, zero_mul, one_mul, zero_add]

/-- Peak height of `Re K₂` at `ω = σ` equals `1 / Γ ^ 2 = K_LIT(σ; σ, Γ)`. -/
theorem re_doublePoleKernel_peak (σ : ℝ) {Γ : ℝ} (hΓ : Γ ≠ 0) :
    (doublePoleKernel σ σ Γ).re = (Γ ^ 2)⁻¹ := by
  rw [re_doublePoleKernel_eq σ σ hΓ]
  have hΓ2 : Γ ^ 2 ≠ 0 := pow_ne_zero 2 hΓ
  field_simp [hΓ2]
  ring

/-- Narrower core: `Re K₂(ω; σ, Γ) < K_LIT(ω; σ, Γ)` whenever `ω ≠ σ` and `Γ ≠ 0`. -/
theorem re_doublePoleKernel_lt_litKernel {ω σ Γ : ℝ} (hω : ω ≠ σ) (hΓ : Γ ≠ 0) :
    (doublePoleKernel ω σ Γ).re < litKernel ω σ Γ := by
  rw [re_doublePoleKernel_eq ω σ hΓ, litKernel_def]
  have hden : 0 < (ω - σ) ^ 2 + Γ ^ 2 :=
    add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero hΓ)
  have hsub : 0 < (ω - σ) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.2 hω)
  rw [div_lt_iff₀ (sq_pos_of_pos hden)]
  have hinv : ((ω - σ) ^ 2 + Γ ^ 2)⁻¹ * ((ω - σ) ^ 2 + Γ ^ 2) ^ 2 = (ω - σ) ^ 2 + Γ ^ 2 := by
    field_simp [hden.ne']
  rw [hinv]
  linarith

/-- Negative side lobes: `Re K₂(ω; σ, Γ) < 0` whenever `|ω - σ| > |Γ|` and `Γ ≠ 0`. -/
theorem re_doublePoleKernel_neg_of_gt {ω σ Γ : ℝ} (hΓ : Γ ≠ 0) (hgt : |Γ| < |ω - σ|) :
    (doublePoleKernel ω σ Γ).re < 0 := by
  rw [re_doublePoleKernel_eq ω σ hΓ]
  have hden : 0 < ((ω - σ) ^ 2 + Γ ^ 2) ^ 2 :=
    sq_pos_of_pos (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero hΓ))
  apply div_neg_of_neg_of_pos _ hden
  have hsq : Γ ^ 2 < (ω - σ) ^ 2 := by
    rw [← sq_abs Γ, ← sq_abs (ω - σ)]
    exact sq_lt_sq' (by linarith [abs_nonneg Γ]) hgt
  linarith

/-- Antisymmetry of `Im K₂` about `ω = σ`. -/
theorem im_doublePoleKernel_antisymm (ω σ : ℝ) {Γ : ℝ} (hΓ : Γ ≠ 0) :
    (doublePoleKernel (2 * σ - ω) σ Γ).im = -(doublePoleKernel ω σ Γ).im := by
  rw [im_doublePoleKernel_eq _ _ hΓ, im_doublePoleKernel_eq _ _ hΓ]
  ring

/-- Modulus identity: `‖K₂(ω; σ, Γ)‖ = K_LIT(ω; σ, Γ)`. -/
theorem norm_doublePoleKernel_eq_litKernel (ω σ Γ : ℝ) :
    ‖doublePoleKernel ω σ Γ‖ = litKernel ω σ Γ := by
  rw [doublePoleKernel_def, litKernel_def, norm_neg, norm_inv, norm_pow, Complex.sq_norm,
    Complex.normSq_apply]
  simp [sq]

/-- Uniform pointwise norm bound `‖K₂(ω; σ, Γ)‖ ≤ (Γ ^ 2)⁻¹` for `Γ ≠ 0`. -/
theorem norm_doublePoleKernel_le (ω σ : ℝ) {Γ : ℝ} (hΓ : Γ ≠ 0) :
    ‖doublePoleKernel ω σ Γ‖ ≤ (Γ ^ 2)⁻¹ := by
  rw [norm_doublePoleKernel_eq_litKernel]
  exact litKernel_le_peak ω σ hΓ

/-! ### Integrability, `L²` membership, and total integrals -/

/-- Continuity of `litKernel · σ Γ` for `Γ ≠ 0`. -/
theorem continuous_litKernel (σ : ℝ) {Γ : ℝ} (hΓ : Γ ≠ 0) :
    Continuous fun ω : ℝ ↦ litKernel ω σ Γ := by
  unfold litKernel
  refine (((continuous_id.sub continuous_const).pow 2).add continuous_const).inv₀ fun ω ↦ ?_
  exact ne_of_gt (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero hΓ))

/-- Continuity of `csKernel · σ Γ` for `Γ ≠ 0`. -/
theorem continuous_csKernel (σ : ℝ) {Γ : ℝ} (hΓ : Γ ≠ 0) :
    Continuous fun ω : ℝ ↦ csKernel ω σ Γ := by
  unfold csKernel
  refine continuous_const.mul ?_
  refine ((Complex.continuous_ofReal.comp (continuous_id.sub continuous_const)).add
    continuous_const).inv₀ fun ω ↦ sub_add_I_mul_ne_zero ω σ hΓ

/-- Continuity of `doublePoleKernel · σ Γ` for `Γ ≠ 0`. -/
theorem continuous_doublePoleKernel (σ : ℝ) {Γ : ℝ} (hΓ : Γ ≠ 0) :
    Continuous fun ω : ℝ ↦ doublePoleKernel ω σ Γ := by
  unfold doublePoleKernel
  refine ((((Complex.continuous_ofReal.comp (continuous_id.sub continuous_const)).add
    continuous_const).pow 2).inv₀ fun ω ↦ ?_).neg
  exact pow_ne_zero 2 (sub_add_I_mul_ne_zero ω σ hΓ)

/-- Integrability of the Lorentzian kernel `ω ↦ K_LIT(ω; σ, Γ)` for `Γ ≠ 0`. -/
theorem integrable_litKernel (σ : ℝ) {Γ : ℝ} (hΓ : Γ ≠ 0) :
    Integrable (fun ω : ℝ ↦ litKernel ω σ Γ) volume := by
  have h1 : Integrable (fun u : ℝ ↦ (1 + u ^ 2)⁻¹) volume := integrable_inv_one_add_sq
  have h2 : Integrable (fun ω : ℝ ↦ (1 + (Γ⁻¹ * (ω - σ)) ^ 2)⁻¹) volume := by
    have hcomp := h1.comp_mul_left' (inv_ne_zero hΓ)
    simpa [sub_eq_add_neg] using hcomp.comp_sub_right σ
  have h3 := h2.const_mul (Γ ^ 2)⁻¹
  refine h3.congr (Eventually.of_forall fun ω ↦ ?_)
  dsimp only
  rw [litKernel_def]
  have hΓ2 : Γ ^ 2 ≠ 0 := pow_ne_zero 2 hΓ
  field_simp [hΓ, hΓ2]
  ring

/-- Total integral of the Lorentzian kernel: `∫ ω, K_LIT(ω; σ, Γ) = π / Γ` for `Γ > 0`. -/
theorem integral_litKernel (σ : ℝ) {Γ : ℝ} (hΓ : 0 < Γ) :
    ∫ ω : ℝ, litKernel ω σ Γ = Real.pi / Γ := by
  have hΓ0 : Γ ≠ 0 := hΓ.ne'
  have heq : (fun ω : ℝ ↦ litKernel ω σ Γ) =
      fun ω : ℝ ↦ (Γ ^ 2)⁻¹ * (1 + (Γ⁻¹ * (ω - σ)) ^ 2)⁻¹ := by
    ext ω
    rw [litKernel_def]
    have hΓ2 : Γ ^ 2 ≠ 0 := pow_ne_zero 2 hΓ0
    field_simp [hΓ0, hΓ2]
    ring
  rw [heq, MeasureTheory.integral_const_mul, MeasureTheory.integral_sub_right_eq_self
    (fun x : ℝ ↦ (1 + (Γ⁻¹ * x) ^ 2)⁻¹) σ,
    Measure.integral_comp_mul_left (fun x : ℝ ↦ (1 + x ^ 2)⁻¹) (Γ⁻¹)]
  rw [integral_univ_inv_one_add_sq, smul_eq_mul, inv_inv, abs_of_pos hΓ]
  field_simp [hΓ0]

/-- Integrability of the double-pole kernel `ω ↦ K₂(ω; σ, Γ)` for `Γ ≠ 0`. -/
theorem integrable_doublePoleKernel (σ : ℝ) {Γ : ℝ} (hΓ : Γ ≠ 0) :
    Integrable (fun ω : ℝ ↦ doublePoleKernel ω σ Γ) volume := by
  refine (integrable_litKernel σ hΓ).mono'
    (continuous_doublePoleKernel σ hΓ).aestronglyMeasurable
    (Eventually.of_forall fun ω ↦ ?_)
  rw [norm_doublePoleKernel_eq_litKernel]

/-- Vanishing zeroth moment of the double-pole kernel: `∫ ω, K₂(ω; σ, Γ) = 0` for `Γ ≠ 0`.
This expresses the insensitivity of the double-pole transform to additive constants in `R`. -/
theorem integral_doublePoleKernel_eq_zero (σ : ℝ) {Γ : ℝ} (hΓ : Γ ≠ 0) :
    ∫ ω : ℝ, doublePoleKernel ω σ Γ = 0 := by
  have hint : Integrable (fun ω : ℝ ↦ doublePoleKernel ω σ Γ) volume :=
    integrable_doublePoleKernel σ hΓ
  have hprim : ∀ ω : ℝ, HasDerivAt (fun x : ℝ ↦ (((x - σ : ℝ) : ℂ) + I * (Γ : ℂ))⁻¹)
      (doublePoleKernel ω σ Γ) ω := by
    intro ω
    have h1 : HasDerivAt (fun x : ℝ ↦ ((x - σ : ℝ) : ℂ) + I * (Γ : ℂ)) 1 ω := by
      have hx : HasDerivAt (fun x : ℝ ↦ (x : ℂ)) 1 ω := Complex.ofRealCLM.hasDerivAt
      have hsub : HasDerivAt (fun x : ℝ ↦ (x : ℂ) - (σ : ℂ)) (1 - 0) ω :=
        hx.sub (hasDerivAt_const ω (σ : ℂ))
      have hadd : HasDerivAt (fun x : ℝ ↦ (x : ℂ) - (σ : ℂ) + I * (Γ : ℂ)) (1 - 0 + 0) ω :=
        hsub.add (hasDerivAt_const ω (I * (Γ : ℂ)))
      convert hadd using 1
      · ext x; push_cast; rfl
      · ring
    have h2 := h1.inv (sub_add_I_mul_ne_zero ω σ hΓ)
    convert h2 using 1
    rw [doublePoleKernel_def, neg_div, one_div]
  have hlim_top : Tendsto (fun x : ℝ ↦ (((x - σ : ℝ) : ℂ) + I * (Γ : ℂ))⁻¹) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero' (g := fun x : ℝ ↦ (|x - σ|)⁻¹) (Eventually.of_forall fun _ ↦ norm_nonneg _)
      ?_ ?_
    · filter_upwards [eventually_gt_atTop σ] with x hx
      rw [norm_inv]
      have hre : |x - σ| ≤ ‖((x - σ : ℝ) : ℂ) + I * (Γ : ℂ)‖ := by
        simpa using Complex.abs_re_le_norm (((x - σ : ℝ) : ℂ) + I * (Γ : ℂ))
      exact inv_anti₀ (abs_pos.2 (sub_ne_zero.2 hx.ne')) hre
    · have hsub : Tendsto (fun x : ℝ ↦ |x - σ|) atTop atTop :=
        tendsto_abs_atTop_atTop.comp (tendsto_id.atTop_add tendsto_const_nhds)
      exact tendsto_inv_atTop_zero.comp hsub
  have hlim_bot : Tendsto (fun x : ℝ ↦ (((x - σ : ℝ) : ℂ) + I * (Γ : ℂ))⁻¹) atBot (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero' (g := fun x : ℝ ↦ (|x - σ|)⁻¹) (Eventually.of_forall fun _ ↦ norm_nonneg _)
      ?_ ?_
    · filter_upwards [eventually_lt_atBot σ] with x hx
      rw [norm_inv]
      have hre : |x - σ| ≤ ‖((x - σ : ℝ) : ℂ) + I * (Γ : ℂ)‖ := by
        simpa using Complex.abs_re_le_norm (((x - σ : ℝ) : ℂ) + I * (Γ : ℂ))
      exact inv_anti₀ (abs_pos.2 (sub_ne_zero.2 hx.ne)) hre
    · have hsub : Tendsto (fun x : ℝ ↦ |x - σ|) atBot atTop :=
        tendsto_abs_atBot_atTop.comp (tendsto_id.atBot_add tendsto_const_nhds)
      exact tendsto_inv_atTop_zero.comp hsub
  simpa using integral_of_hasDerivAt_of_tendsto hprim hint hlim_bot hlim_top

/-- The complex Stieltjes kernel belongs to `L²(ℝ)` for `Γ ≠ 0`. -/
theorem memLp_csKernel (σ : ℝ) {Γ : ℝ} (hΓ : Γ ≠ 0) :
    MemLp (fun ω : ℝ ↦ csKernel ω σ Γ) 2 volume := by
  refine (memLp_two_iff_integrable_sq_norm (continuous_csKernel σ hΓ).aestronglyMeasurable).2 ?_
  have h_eq : (fun ω : ℝ ↦ ‖csKernel ω σ Γ‖ ^ 2) = fun ω : ℝ ↦ (Γ ^ 2)⁻¹ * litKernel ω σ Γ := by
    ext ω
    rw [norm_csKernel, litKernel_def, inv_pow, mul_pow, sq_abs,
      Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _)), mul_inv]
  rw [h_eq]
  exact (integrable_litKernel σ hΓ).const_mul _

/-! ### Bounded Borel symbols for spectral functional calculus -/

/-- The shifted Lorentzian kernel `E ↦ K_LIT(E - E₀; σ, Γ)` as a bounded Borel symbol on `ℝ`. -/
def litKernelSymbol (E₀ σ : ℝ) {Γ : ℝ} (hΓ : Γ ≠ 0) : TauCeti.BoundedBorelFunction ℝ :=
  TauCeti.BoundedBorelFunction.ofFunction
    (fun E : ℝ ↦ (litKernel (E - E₀) σ Γ : ℂ))
    (Complex.continuous_ofReal.comp
      ((continuous_litKernel σ hΓ).comp (continuous_id.sub continuous_const))).measurable
    ⟨(Γ ^ 2)⁻¹, inv_nonneg.2 (sq_nonneg _), fun E ↦ by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (litKernel_pos _ _ hΓ)]
      exact litKernel_le_peak _ _ hΓ⟩

@[simp]
theorem litKernelSymbol_apply (E₀ σ : ℝ) {Γ : ℝ} (hΓ : Γ ≠ 0) (E : ℝ) :
    litKernelSymbol E₀ σ hΓ E = (litKernel (E - E₀) σ Γ : ℂ) :=
  TauCeti.BoundedBorelFunction.ofFunction_apply ..

/-- The shifted complex Stieltjes kernel `E ↦ K_CS(E - E₀; σ, Γ)` as a bounded Borel symbol. -/
def csKernelSymbol (E₀ σ : ℝ) {Γ : ℝ} (hΓ : Γ ≠ 0) : TauCeti.BoundedBorelFunction ℝ :=
  TauCeti.BoundedBorelFunction.ofFunction
    (fun E : ℝ ↦ csKernel (E - E₀) σ Γ)
    ((continuous_csKernel σ hΓ).comp (continuous_id.sub continuous_const)).measurable
    ⟨(Γ ^ 2)⁻¹, inv_nonneg.2 (sq_nonneg _), fun _ ↦ norm_csKernel_le _ _ hΓ⟩

@[simp]
theorem csKernelSymbol_apply (E₀ σ : ℝ) {Γ : ℝ} (hΓ : Γ ≠ 0) (E : ℝ) :
    csKernelSymbol E₀ σ hΓ E = csKernel (E - E₀) σ Γ :=
  TauCeti.BoundedBorelFunction.ofFunction_apply ..

/-- The shifted double-pole kernel `E ↦ K₂(E - E₀; σ, Γ)` as a bounded Borel symbol. -/
def doublePoleKernelSymbol (E₀ σ : ℝ) {Γ : ℝ} (hΓ : Γ ≠ 0) : TauCeti.BoundedBorelFunction ℝ :=
  TauCeti.BoundedBorelFunction.ofFunction
    (fun E : ℝ ↦ doublePoleKernel (E - E₀) σ Γ)
    ((continuous_doublePoleKernel σ hΓ).comp (continuous_id.sub continuous_const)).measurable
    ⟨(Γ ^ 2)⁻¹, inv_nonneg.2 (sq_nonneg _), fun _ ↦ norm_doublePoleKernel_le _ _ hΓ⟩

@[simp]
theorem doublePoleKernelSymbol_apply (E₀ σ : ℝ) {Γ : ℝ} (hΓ : Γ ≠ 0) (E : ℝ) :
    doublePoleKernelSymbol E₀ σ hΓ E = doublePoleKernel (E - E₀) σ Γ :=
  TauCeti.BoundedBorelFunction.ofFunction_apply ..

/-! ### Non-evenness witnesses (convolution argument-order erratum) -/

/-- Witness showing that `K_CS(ω; σ, Γ)` is not equal to `K_CS(σ - ω; 0, Γ)`:
at `ω = 1, σ = 0, Γ = 1`, the real parts have opposite signs (`-1/2` vs `1/2`). -/
theorem csKernel_not_even_witness :
    csKernel 1 0 1 ≠ csKernel (0 - 1) 0 1 := by
  intro h
  have hre := congrArg Complex.re h
  rw [re_csKernel_eq 1 0 one_ne_zero, re_csKernel_eq (0 - 1) 0 one_ne_zero] at hre
  norm_num [litKernel_def] at hre

/-- Witness showing that `K₂(ω; σ, Γ)` is not equal to `K₂(σ - ω; 0, Γ)`:
at `ω = 1, σ = 0, Γ = 1`, the imaginary parts have opposite signs (`1/2` vs `-1/2`). -/
theorem doublePoleKernel_not_even_witness :
    doublePoleKernel 1 0 1 ≠ doublePoleKernel (0 - 1) 0 1 := by
  intro h
  have him := congrArg Complex.im h
  rw [im_doublePoleKernel_eq 1 0 one_ne_zero, im_doublePoleKernel_eq (0 - 1) 0 one_ne_zero] at him
  norm_num at him

end Papers.arxiv_2609_05887
