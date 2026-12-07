module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sebastiano Cominelli, Régis Cottereau,
   Sergey Gavrilyuk, Bruno Lombard, Fabien Petitpas, "Strongly non-linear continuous model for
   wave propagation in 2D granular media: derivation and hyperbolicity analysis",
   arXiv:2610.31738 (v2), https://arxiv.org/abs/2610.31738. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2610_31738.Defs

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Bilinear
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.DivergenceTheorem
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.InnerProductSpace.NormPow

/-!
# Section 2: Homogenization, Potential Derivatives, Taylor Expansion, and Boussinesq Trick

Formalization of Section 2 of `arXiv:2610.31738v2`:
1. Reference densities for 1D and hexagonal sphere/disk packings.
2. Hertzian contact force-energy differentiation and global `C^1` regularity.
3. First and second Fréchet derivatives (`h` and `H`) of the single-direction potential `h(b)`,
   symmetry of `H`, and indefiniteness of `H` along parallel and orthogonal directions.
4. Fourth-order long-wavelength Taylor expansion of symmetric neighbor differences, parity
   cancellation of `O(ε⁵)` terms, and matching of `thirdGradEnergy` to `o(ε⁴)`.
5. Spatial integration by parts eliminating third-order gradients (`thirdGradEnergy` to
   `secondGradEnergy`), the space-time Boussinesq trick yielding non-negative `K` and `V`, and
   non-negativity of the 2D stack functionals.

## Main declarations
- `Papers.«arxiv-2610.31738».linearSpherePackingDensity_eq_volume_ratio`,
  `Papers.«arxiv-2610.31738».hexSpherePackingDensity_eq_volume_ratio`: packing density ratios.
- `Papers.«arxiv-2610.31738».hasDerivAt_contactEnergy`,
  `Papers.«arxiv-2610.31738».contDiff_hertzForce`,
  `Papers.«arxiv-2610.31738».specificContactEnergy_eq_div_two_spheres`: Hertz law properties.
- `Papers.«arxiv-2610.31738».hasFDerivAt_chainPotential`,
  `Papers.«arxiv-2610.31738».hasFDerivAt_chainPotentialGrad`,
  `Papers.«arxiv-2610.31738».chainPotentialHess_transpose`,
  `Papers.«arxiv-2610.31738».chainPotentialHess_quadForm_parallel`,
  `Papers.«arxiv-2610.31738».chainPotentialHess_quadForm_orth`: chain potential calculus.
- `Papers.«arxiv-2610.31738».psiPlus`, `Papers.«arxiv-2610.31738».psiMinus`,
  `Papers.«arxiv-2610.31738».psiMinus_add_psiPlus_isLittleO`,
  `Papers.«arxiv-2610.31738».psi_hess_symm_add_isBigO`,
  `Papers.«arxiv-2610.31738».thirdGradEnergy_taylor_avg_isLittleO`: long-wavelength expansion.
- `Papers.«arxiv-2610.31738».integral2_thirdGradEnergy_eq_secondGradEnergy`,
  `Papers.«arxiv-2610.31738».boussinesq_action_identity`,
  `Papers.«arxiv-2610.31738».stackKinetic2D_nonneg`,
  `Papers.«arxiv-2610.31738».stackPotential2D_nonneg`: variational IBP, Boussinesq trick,
  and energy non-negativity.

## Source correspondence
- `main_text.tex` (`arXiv:2610.31738v2`), Section 2 (lines
  136–497).

## Formalization notes
- None in Section 2.
-/

public section

namespace Papers.arxiv_2610_31738

open Asymptotics Filter MeasureTheory Set Topology
open scoped InnerProductSpace Interval

/-! ### 1. Packing Reference Densities -/

/-- Effective density of a 1D chain of spheres of radius `R` and intrinsic density `ρp`. -/
theorem linearSpherePackingDensity_eq_volume_ratio {R ρp : ℝ} (hR : R ≠ 0) :
    ((4 / 3 : ℝ) * Real.pi * R ^ 3 * ρp) / (8 * R ^ 3) = linearSpherePackingDensity ρp := by
  rw [linearSpherePackingDensity_def]
  have hR3 : R ^ 3 ≠ 0 := pow_ne_zero 3 hR
  field_simp
  ring

/-- Effective density of a 2D hexagonal packing of spheres of radius `R`. -/
theorem hexSpherePackingDensity_eq_volume_ratio {R ρp : ℝ} (hR : R ≠ 0) :
    ((4 / 3 : ℝ) * Real.pi * R ^ 3 * ρp) / (4 * Real.sqrt 3 * R ^ 3) =
      hexSpherePackingDensity ρp := by
  rw [hexSpherePackingDensity_def]
  have hR3 : R ^ 3 ≠ 0 := pow_ne_zero 3 hR
  have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hsq_ne : Real.sqrt 3 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  field_simp
  rw [hsq]
  ring

/-- 2D area filling fraction of a 1D chain of disks of radius `R`. -/
theorem linearDiskPackingFraction_eq_area_ratio {R : ℝ} (hR : R ≠ 0) :
    (Real.pi * R ^ 2) / (4 * R ^ 2) = linearDiskPackingFraction := by
  rw [linearDiskPackingFraction_def]
  have hR2 : R ^ 2 ≠ 0 := pow_ne_zero 2 hR
  field_simp

/-- 2D area filling fraction of a 2D hexagonal packing of disks of radius `R`. -/
theorem hexDiskPackingFraction_eq_area_ratio {R : ℝ} (hR : R ≠ 0) :
    (Real.pi * R ^ 2) / (2 * Real.sqrt 3 * R ^ 2) = hexDiskPackingFraction := by
  rw [hexDiskPackingFraction_def]
  have hR2 : R ^ 2 ≠ 0 := pow_ne_zero 2 hR
  have hsq_ne : Real.sqrt 3 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  field_simp

/-! ### 2. Hertzian Contact Law, Regularity, and Mass-Specific Energy -/

private theorem hasDerivAt_max_zero_rpow {p : ℝ} (hp : 1 < p) (δ : ℝ) :
    HasDerivAt (fun x : ℝ ↦ (max x 0) ^ p) (p * (max δ 0) ^ (p - 1)) δ := by
  have hp1_pos : 0 < p - 1 := sub_pos.mpr hp
  have hp_pos : 0 < p := by linarith
  rcases lt_trichotomy δ 0 with hlt | rfl | hgt
  · have hev : (fun x : ℝ ↦ (max x 0) ^ p) =ᶠ[𝓝 δ] fun _ ↦ (0 : ℝ) := by
      filter_upwards [Iio_mem_nhds hlt] with x hx
      rw [max_eq_right hx.le, Real.zero_rpow hp_pos.ne']
    have h0 : p * (max δ 0) ^ (p - 1) = 0 := by
      rw [max_eq_right hlt.le, Real.zero_rpow hp1_pos.ne', mul_zero]
    rw [h0]
    exact (hasDerivAt_const δ (0 : ℝ)).congr_of_eventuallyEq hev
  · rw [max_self, Real.zero_rpow hp1_pos.ne', mul_zero, hasDerivAt_iff_tendsto_slope]
    have hslope : slope (fun x : ℝ ↦ (max x 0) ^ p) 0 =ᶠ[𝓝[≠] 0]
        fun x ↦ (max x 0) ^ (p - 1) := by
      filter_upwards [self_mem_nhdsWithin] with x hx
      rw [slope_def_field, max_self, Real.zero_rpow hp_pos.ne', sub_zero, sub_zero]
      rcases le_or_gt x 0 with hle | hgt
      · rw [max_eq_right hle, Real.zero_rpow hp_pos.ne', Real.zero_rpow hp1_pos.ne', zero_div]
      · rw [max_eq_left hgt.le, Real.rpow_sub hgt, Real.rpow_one]
    have htend : Tendsto (fun x : ℝ ↦ (max x 0) ^ (p - 1)) (𝓝[≠] 0) (𝓝 0) := by
      have hcont : Continuous (fun x : ℝ ↦ (max x 0) ^ (p - 1)) :=
        (Real.continuous_rpow_const hp1_pos.le).comp (continuous_id.max continuous_const)
      have hlim : Tendsto (fun x : ℝ ↦ (max x 0) ^ (p - 1)) (𝓝[≠] 0) (𝓝 0) := by
        simpa [max_self, Real.zero_rpow hp1_pos.ne'] using
          (hcont.continuousAt (x := 0)).tendsto.mono_left (nhdsWithin_le_nhds (s := ({0}ᶜ : Set ℝ)))
      exact hlim
    exact htend.congr' (EventuallyEq.symm hslope)
  · have hev : (fun x : ℝ ↦ (max x 0) ^ p) =ᶠ[𝓝 δ] fun x ↦ x ^ p := by
      filter_upwards [Ioi_mem_nhds hgt] with x hx
      rw [max_eq_left hx.le]
    rw [max_eq_left hgt.le]
    exact (Real.hasDerivAt_rpow_const (Or.inl hgt.ne')).congr_of_eventuallyEq hev

/-- The contact potential energy has derivative equal to the contact force for all `δ : ℝ`. -/
theorem hasDerivAt_contactEnergy {Ep νp R n : ℝ} (hn : 0 < n) (δ : ℝ) :
    HasDerivAt (contactEnergy Ep νp R n) (contactForce Ep νp R n δ) δ := by
  have h1 : (1 : ℝ) < n + 1 := by linarith
  have hn1 : n + 1 ≠ 0 := by linarith
  let c : ℝ := (Real.sqrt 2 * Ep / (3 * (1 - νp ^ 2))) * Real.sqrt R
  have hpow := hasDerivAt_max_zero_rpow h1 δ
  have hdiv : HasDerivAt (fun x : ℝ ↦ c * ((max x 0) ^ (n + 1) / (n + 1)))
      (c * (((n + 1) * (max δ 0) ^ ((n + 1) - 1)) / (n + 1))) δ :=
    (hpow.div_const (n + 1)).const_mul c
  have hfun : contactEnergy Ep νp R n = fun x : ℝ ↦ c * ((max x 0) ^ (n + 1) / (n + 1)) := by
    ext x
    rw [contactEnergy_def]
  have hval : c * (((n + 1) * (max δ 0) ^ ((n + 1) - 1)) / (n + 1)) =
      contactForce Ep νp R n δ := by
    rw [contactForce_def, add_sub_cancel_right, mul_div_cancel_left₀ _ hn1]
  rw [hfun, ← hval]
  exact hdiv

/-- The Hertzian normal force `F_H(δ)` (`n = 3/2`) is `C¹` on all of `ℝ`. -/
theorem contDiff_hertzForce (Ep νp R : ℝ) :
    ContDiff ℝ 1 (hertzForce Ep νp R) := by
  rw [contDiff_one_iff_deriv]
  let c : ℝ := (Real.sqrt 2 * Ep / (3 * (1 - νp ^ 2))) * Real.sqrt R
  have hfun : hertzForce Ep νp R = fun x : ℝ ↦ c * (max x 0) ^ (3 / 2 : ℝ) := by
    ext x
    rw [hertzForce_def, contactForce_def]
  have hderiv : ∀ δ : ℝ, HasDerivAt (hertzForce Ep νp R)
      (c * ((3 / 2 : ℝ) * (max δ 0) ^ ((3 / 2 : ℝ) - 1))) δ := by
    intro δ
    rw [hfun]
    exact (hasDerivAt_max_zero_rpow (by norm_num) δ).const_mul c
  refine ⟨fun δ ↦ (hderiv δ).differentiableAt, ?_⟩
  have hEq : deriv (hertzForce Ep νp R) =
      fun δ : ℝ ↦ c * ((3 / 2 : ℝ) * (max δ 0) ^ ((3 / 2 : ℝ) - 1)) := by
    ext δ
    exact (hderiv δ).deriv
  rw [hEq]
  have hcont : Continuous (fun δ : ℝ ↦ (max δ 0) ^ ((3 / 2 : ℝ) - 1)) :=
    (Real.continuous_rpow_const (by norm_num)).comp (continuous_id.max continuous_const)
  exact continuous_const.mul (continuous_const.mul hcont)

/-- Normalizing the contact energy by the mass of two spheres yields `specificContactEnergy` with
constant `hertzConstant`. -/
theorem specificContactEnergy_eq_div_two_spheres {Ep ρp νp R n δ : ℝ}
    (hR : 0 < R) (hρ : ρp ≠ 0) (hν : 1 - νp ^ 2 ≠ 0) :
    contactEnergy Ep νp R n δ / (2 * ((4 / 3 : ℝ) * Real.pi * R ^ 3 * ρp)) =
      specificContactEnergy (hertzConstant Ep ρp νp R) n δ := by
  rw [contactEnergy_def, specificContactEnergy_def, hertzConstant_def]
  have hR52 : R ^ (5 / 2 : ℝ) * R ^ (1 / 2 : ℝ) = R ^ 3 := by
    rw [← Real.rpow_add hR]
    norm_num
  have hsqrtR : Real.sqrt R = R ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow R
  have hRpow_ne : R ^ (5 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hR _).ne'
  have hRne : R ≠ 0 := hR.ne'
  rw [hsqrtR]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp
  rw [← hR52]
  ring

/-! ### 3. Chain Potential Derivatives and Indefiniteness of `H` -/

/-- First Fréchet derivative of `b ↦ h(b)` on the active-compression locus `‖b‖ < ‖a‖`, `b ≠ 0`. -/
theorem hasFDerivAt_chainPotential {kH n : ℝ} (hn : 0 < n)
    {a b : EuclideanSpace ℝ (Fin 2)} (hb : b ≠ 0) (hab : ‖b‖ < ‖a‖) :
    HasFDerivAt (chainPotential kH n a)
      (innerSL ℝ (chainPotentialGrad kH n a b)) b := by
  have hdiff_pos : 0 < ‖a‖ - ‖b‖ := sub_pos.mpr hab
  have hnorm : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖x‖)
      (‖b‖⁻¹ • innerSL ℝ b) b :=
    TauCeti.hasFDerivAt_norm_of_ne hb
  have hsub : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖a‖ - ‖x‖)
      (-(‖b‖⁻¹ • innerSL ℝ b)) b :=
    hnorm.const_sub (‖a‖)
  have hrpow : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) ↦ (‖a‖ - ‖x‖) ^ (n + 1))
      (((n + 1) * (‖a‖ - ‖b‖) ^ ((n + 1) - 1)) • (-(‖b‖⁻¹ • innerSL ℝ b))) b :=
    hsub.rpow_const (Or.inl hdiff_pos.ne')
  have hmul := hrpow.const_mul (kH / (n + 1))
  have hev : chainPotential kH n a =ᶠ[𝓝 b]
      fun x : EuclideanSpace ℝ (Fin 2) ↦ (kH / (n + 1)) * (‖a‖ - ‖x‖) ^ (n + 1) := by
    have hopen : IsOpen {x : EuclideanSpace ℝ (Fin 2) | ‖x‖ < ‖a‖} :=
      isOpen_lt continuous_norm continuous_const
    filter_upwards [hopen.mem_nhds hab] with x hx
    rw [chainPotential_def, compression_def, max_eq_left (sub_nonneg.mpr hx.le)]
  have hclm : (kH / (n + 1)) • (((n + 1) * (‖a‖ - ‖b‖) ^ ((n + 1) - 1)) •
      (-(‖b‖⁻¹ • innerSL ℝ b))) = innerSL ℝ (chainPotentialGrad kH n a b) := by
    ext v
    have hn1 : n + 1 ≠ 0 := by linarith
    simp only [smul_apply, neg_apply, innerSL_apply_apply, smul_eq_mul,
      chainPotentialGrad_def, compression_def, max_eq_left hdiff_pos.le,
      real_inner_smul_left, add_sub_cancel_right]
    field_simp
  rw [← hclm]
  exact hmul.congr_of_eventuallyEq hev

/-- Second Fréchet derivative of `b ↦ h(b)` (`HasFDerivAt` of `chainPotentialGrad`) equals the
linear operator associated with `chainPotentialHess`. -/
theorem hasFDerivAt_chainPotentialGrad {kH n : ℝ}
    {a b : EuclideanSpace ℝ (Fin 2)} (hb : b ≠ 0) (hab : ‖b‖ < ‖a‖) :
    HasFDerivAt (chainPotentialGrad kH n a)
      ((Matrix.toEuclideanLin (chainPotentialHess kH n a b)).toContinuousLinearMap) b := by
  have hdiff_pos : 0 < ‖a‖ - ‖b‖ := sub_pos.mpr hab
  have hb_norm_pos : 0 < ‖b‖ := norm_pos_iff.mpr hb
  have hb_ne : ‖b‖ ≠ 0 := hb_norm_pos.ne'
  have hnorm : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖x‖)
      (‖b‖⁻¹ • innerSL ℝ b) b :=
    TauCeti.hasFDerivAt_norm_of_ne hb
  have hsub : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖a‖ - ‖x‖)
      (-(‖b‖⁻¹ • innerSL ℝ b)) b :=
    hnorm.const_sub (‖a‖)
  have hrpow : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) ↦ (‖a‖ - ‖x‖) ^ n)
      ((n * (‖a‖ - ‖b‖) ^ (n - 1)) • (-(‖b‖⁻¹ • innerSL ℝ b))) b :=
    hsub.rpow_const (Or.inl hdiff_pos.ne')
  have hinv : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖x‖⁻¹)
      ((-(‖b‖ ^ 2)⁻¹) • (‖b‖⁻¹ • innerSL ℝ b)) b :=
    (hasFDerivAt_inv hb_ne).comp b hnorm |>.congr_fderiv (by ext v; simp [smul_eq_mul]; ring)
  have hnum := hrpow.const_mul (-kH)
  have hscalar := hnum.mul hinv
  have hfull := hscalar.smul (hasFDerivAt_id b)
  have hev : chainPotentialGrad kH n a =ᶠ[𝓝 b]
      fun x : EuclideanSpace ℝ (Fin 2) ↦ ((-kH * (‖a‖ - ‖x‖) ^ n) * ‖x‖⁻¹) • x := by
    have hopen : IsOpen {x : EuclideanSpace ℝ (Fin 2) | ‖x‖ < ‖a‖} :=
      isOpen_lt continuous_norm continuous_const
    filter_upwards [hopen.mem_nhds hab] with x hx
    rw [chainPotentialGrad_def, compression_def, max_eq_left (sub_nonneg.mpr hx.le), div_eq_mul_inv]
  convert hfull.congr_of_eventuallyEq hev using 1
  ext v i
  simp only [add_apply, smul_apply, ContinuousLinearMap.id_apply,
    ContinuousLinearMap.smulRight_apply, neg_apply, Pi.mul_apply, PiLp.add_apply,
    PiLp.smul_apply, smul_eq_mul, innerSL_apply_apply, PiLp.inner_apply, Fin.sum_univ_two,
    LinearMap.coe_toContinuousLinearMap', Matrix.toEuclideanLin, Matrix.toLpLin_apply,
    Matrix.mulVec, dotProduct, chainPotentialHess_apply, compression_def,
    max_eq_left hdiff_pos.le, RCLike.inner_apply, conj_trivial, id_eq]
  fin_cases i
  · simp only [Fin.isValue, Fin.zero_eta, ↓reduceIte, zero_ne_one]
    field_simp
    ring
  · simp only [Fin.isValue, Fin.mk_one, one_ne_zero, ↓reduceIte]
    field_simp
    ring

/-- The Hessian matrix `H = ∂²h/∂b²` is symmetric. -/
theorem chainPotentialHess_transpose (kH n : ℝ) (a b : EuclideanSpace ℝ (Fin 2)) :
    (chainPotentialHess kH n a b).transpose = chainPotentialHess kH n a b := by
  ext i j
  simp only [Matrix.transpose_apply, chainPotentialHess_apply]
  by_cases h : j = i
  · simp only [h, ↓reduceIte]
  · have h' : i ≠ j := Ne.symm h
    simp only [h, h', ↓reduceIte]
    ring

private theorem chainPotentialHess_quadForm_expand (kH n : ℝ)
    (a b w : EuclideanSpace ℝ (Fin 2)) (hb : b ≠ 0) :
    ⟪Matrix.toEuclideanLin (chainPotentialHess kH n a b) w, w⟫_ℝ =
      (kH * n * (compression a b) ^ (n - 1) / ‖b‖ ^ 2 +
        kH * (compression a b) ^ n / ‖b‖ ^ 3) * (b 0 * w 0 + b 1 * w 1) ^ 2 -
      kH * (compression a b) ^ n / ‖b‖ * (w 0 ^ 2 + w 1 ^ 2) := by
  have hb_ne : ‖b‖ ≠ 0 := norm_ne_zero_iff.mpr hb
  simp only [PiLp.inner_apply, Fin.sum_univ_two, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
    Matrix.mulVec, dotProduct, chainPotentialHess_apply, RCLike.inner_apply, conj_trivial]
  simp only [Fin.isValue, ↓reduceIte, zero_ne_one, one_ne_zero]
  field_simp
  ring

/-- Along a vector `w = c • b` parallel to `b`, `w ⬝ H w = k_H * c² * n * ξ^{n-1} * ‖b‖² ≥ 0`. -/
theorem chainPotentialHess_quadForm_parallel {kH n c : ℝ} {a b w : EuclideanSpace ℝ (Fin 2)}
    (hb : b ≠ 0) (hw : w = c • b) :
    ⟪Matrix.toEuclideanLin (chainPotentialHess kH n a b) w, w⟫_ℝ =
      kH * c ^ 2 * n * (compression a b) ^ (n - 1) * ‖b‖ ^ 2 := by
  subst hw
  have hb_ne : ‖b‖ ≠ 0 := norm_ne_zero_iff.mpr hb
  have hnorm_sq : b 0 ^ 2 + b 1 ^ 2 = ‖b‖ ^ 2 := by
    simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  rw [chainPotentialHess_quadForm_expand kH n a b (c • b) hb]
  have hlin : b 0 * (c • b) 0 + b 1 * (c • b) 1 = c * ‖b‖ ^ 2 := by
    simp only [PiLp.smul_apply, smul_eq_mul]
    linear_combination c * hnorm_sq
  have hwsq : (c • b) 0 ^ 2 + (c • b) 1 ^ 2 = c ^ 2 * ‖b‖ ^ 2 := by
    simp only [PiLp.smul_apply, smul_eq_mul]
    linear_combination c ^ 2 * hnorm_sq
  rw [hlin, hwsq]
  field_simp
  ring

/-- Non-negativity of `w ⬝ H w` for `w` parallel to `b`. -/
theorem chainPotentialHess_quadForm_parallel_nonneg {kH n c : ℝ}
    {a b w : EuclideanSpace ℝ (Fin 2)} (hkH : 0 ≤ kH) (hn : 0 ≤ n) (hb : b ≠ 0)
    (hw : w = c • b) :
    0 ≤ ⟪Matrix.toEuclideanLin (chainPotentialHess kH n a b) w, w⟫_ℝ := by
  rw [chainPotentialHess_quadForm_parallel hb hw]
  have hcomp : 0 ≤ compression a b := by
    rw [compression_def]
    exact le_max_right _ _
  positivity

/-- Along a vector `w` orthogonal to `b`, `w ⬝ H w = -k_H * ξ^n / ‖b‖ * ‖w‖² ≤ 0`. -/
theorem chainPotentialHess_quadForm_orth {kH n : ℝ} {a b w : EuclideanSpace ℝ (Fin 2)}
    (hb : b ≠ 0) (horth : ⟪b, w⟫_ℝ = 0) :
    ⟪Matrix.toEuclideanLin (chainPotentialHess kH n a b) w, w⟫_ℝ =
      -kH * (compression a b) ^ n / ‖b‖ * ‖w‖ ^ 2 := by
  have hbw : b 0 * w 0 + b 1 * w 1 = 0 := by
    simpa [PiLp.inner_apply, Fin.sum_univ_two, mul_comm] using horth
  have hwnorm : w 0 ^ 2 + w 1 ^ 2 = ‖w‖ ^ 2 := by
    simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  rw [chainPotentialHess_quadForm_expand kH n a b w hb, hbw, hwnorm]
  ring

/-- Non-positivity of `w ⬝ H w` for `w` orthogonal to `b`. -/
theorem chainPotentialHess_quadForm_orth_nonpos {kH n : ℝ}
    {a b w : EuclideanSpace ℝ (Fin 2)} (hkH : 0 ≤ kH) (hb : b ≠ 0) (horth : ⟪b, w⟫_ℝ = 0) :
    ⟪Matrix.toEuclideanLin (chainPotentialHess kH n a b) w, w⟫_ℝ ≤ 0 := by
  rw [chainPotentialHess_quadForm_orth hb horth]
  have hcomp : 0 ≤ compression a b := by
    rw [compression_def]
    exact le_max_right _ _
  have hnum : 0 ≤ kH * (compression a b) ^ n / ‖b‖ * ‖w‖ ^ 2 := by positivity
  have hneg : -kH * (compression a b) ^ n / ‖b‖ * ‖w‖ ^ 2 =
      -(kH * (compression a b) ^ n / ‖b‖ * ‖w‖ ^ 2) := by ring
  rw [hneg]
  linarith

/-! ### 4. Long-Wavelength Taylor Expansion and Parity Cancellation -/

/-- Forward neighbor displacement remainder `ψ⁺(ε) = φ(ε) - φ(0) - ε • φ'(0)`. -/
noncomputable def psiPlus (φ : ℝ → EuclideanSpace ℝ (Fin 2)) (ε : ℝ) :
    EuclideanSpace ℝ (Fin 2) :=
  φ ε - φ 0 - ε • deriv φ 0

lemma psiPlus_def (φ : ℝ → EuclideanSpace ℝ (Fin 2)) (ε : ℝ) :
    psiPlus φ ε = φ ε - φ 0 - ε • deriv φ 0 := by rfl

/-- Backward neighbor displacement remainder `ψ⁻(ε) = φ(0) - φ(-ε) - ε • φ'(0)`. -/
noncomputable def psiMinus (φ : ℝ → EuclideanSpace ℝ (Fin 2)) (ε : ℝ) :
    EuclideanSpace ℝ (Fin 2) :=
  φ 0 - φ (-ε) - ε • deriv φ 0

lemma psiMinus_def (φ : ℝ → EuclideanSpace ℝ (Fin 2)) (ε : ℝ) :
    psiMinus φ ε = φ 0 - φ (-ε) - ε • deriv φ 0 := by rfl

private lemma taylorWithinEval_univ_zero_three (φ : ℝ → EuclideanSpace ℝ (Fin 2)) (s : ℝ) :
    taylorWithinEval φ 3 Set.univ 0 s =
      φ 0 + s • deriv φ 0 + ((1 / 2 : ℝ) * s ^ 2) • iteratedDeriv 2 φ 0 +
        ((1 / 6 : ℝ) * s ^ 3) • iteratedDeriv 3 φ 0 := by
  have hfun := taylor_within_apply φ 3 Set.univ 0 s
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, sub_zero,
    iteratedDerivWithin_univ, Nat.factorial_zero, Nat.cast_one, inv_one, pow_zero, mul_one,
    iteratedDeriv_zero, Nat.factorial_one, pow_one, one_mul, iteratedDeriv_one,
    Nat.factorial_two, Nat.cast_ofNat] at hfun
  have h3 : ((Nat.factorial 3 : ℝ)⁻¹ * s ^ 3) = (1 / 6 : ℝ) * s ^ 3 := by
    norm_num [Nat.factorial_succ]
  rw [hfun, h3]
  norm_num [add_assoc]

private lemma taylorWithinEval_univ_zero_four (φ : ℝ → EuclideanSpace ℝ (Fin 2)) (s : ℝ) :
    taylorWithinEval φ 4 Set.univ 0 s =
      taylorWithinEval φ 3 Set.univ 0 s + ((1 / 24 : ℝ) * s ^ 4) • iteratedDeriv 4 φ 0 := by
  rw [taylorWithinEval_succ]
  simp only [sub_zero, iteratedDerivWithin_univ, Nat.factorial_succ, Nat.factorial_zero,
    Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
  norm_num

private lemma tendsto_neg_zero : Tendsto (fun x : ℝ ↦ -x) (𝓝 (0 : ℝ)) (𝓝 (0 : ℝ)) := by
  simpa using (continuous_neg.continuousAt (x := (0 : ℝ))).tendsto

private lemma isBigO_smul_pow {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (c : ℝ) (v : E) (k : ℕ) :
    (fun ε : ℝ ↦ (c * ε ^ k) • v) =O[𝓝 0] fun ε ↦ ε ^ k := by
  refine IsBigO.of_bound (|c| * ‖v‖) (Eventually.of_forall fun ε ↦ ?_)
  rw [norm_smul, Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
  ring_nf
  exact le_rfl

/-- Asymptotic expansion `ψ⁺(ε) = 1/2 ε² φ''(0) + 1/6 ε³ φ'''(0) + o(ε³)`. -/
theorem psiPlus_taylor_isLittleO {φ : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hφ : ContDiff ℝ 3 φ) :
    (fun ε : ℝ ↦ psiPlus φ ε - (((1 / 2 : ℝ) * ε ^ 2) • iteratedDeriv 2 φ 0 +
      ((1 / 6 : ℝ) * ε ^ 3) • iteratedDeriv 3 φ 0)) =o[𝓝 0] fun ε ↦ ε ^ 3 := by
  have ht := taylor_isLittleO_univ (x₀ := (0 : ℝ)) hφ
  refine (ht.congr_left fun ε ↦ ?_).congr_right (fun ε ↦ by simp)
  rw [psiPlus_def, taylorWithinEval_univ_zero_three]
  abel

/-- Asymptotic expansion `ψ⁻(ε) = -1/2 ε² φ''(0) + 1/6 ε³ φ'''(0) + o(ε³)`. -/
theorem psiMinus_taylor_isLittleO {φ : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hφ : ContDiff ℝ 3 φ) :
    (fun ε : ℝ ↦ psiMinus φ ε - (-((1 / 2 : ℝ) * ε ^ 2) • iteratedDeriv 2 φ 0 +
      ((1 / 6 : ℝ) * ε ^ 3) • iteratedDeriv 3 φ 0)) =o[𝓝 0] fun ε ↦ ε ^ 3 := by
  have ht := (taylor_isLittleO_univ (x₀ := (0 : ℝ)) hφ).comp_tendsto tendsto_neg_zero
  have hneg : (fun ε : ℝ ↦ (-ε - 0) ^ 3) =O[𝓝 0] fun ε ↦ ε ^ 3 := by
    refine IsBigO.of_bound 1 (Eventually.of_forall fun ε ↦ ?_)
    simp [norm_pow]
  have hcomp := ht.neg_left.trans_isBigO hneg
  refine hcomp.congr_left fun ε ↦ ?_
  rw [Function.comp_apply, psiMinus_def, taylorWithinEval_univ_zero_three]
  have h3 : (-ε) ^ 3 = -(ε ^ 3) := by ring
  simp only [neg_sq, neg_smul, h3]
  module

/-- Sum `ψ⁻ + ψ⁺ = 1/3 ε³ φ'''(0) + o(ε⁴)` for `C⁴` displacements (Eq. 2.28 / line 361). -/
theorem psiMinus_add_psiPlus_isLittleO {φ : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hφ : ContDiff ℝ 4 φ) :
    (fun ε : ℝ ↦ psiMinus φ ε + psiPlus φ ε - ((1 / 3 : ℝ) * ε ^ 3) • iteratedDeriv 3 φ 0)
      =o[𝓝 0] fun ε ↦ ε ^ 4 := by
  have ht4 : (fun x : ℝ ↦ φ x - taylorWithinEval φ 4 Set.univ 0 x) =o[𝓝 0]
      fun x ↦ x ^ 4 := by
    simpa using taylor_isLittleO_univ (x₀ := (0 : ℝ)) hφ
  have h4_neg : (fun ε : ℝ ↦ φ (-ε) - taylorWithinEval φ 4 Set.univ 0 (-ε)) =o[𝓝 0]
      fun ε ↦ ε ^ 4 := by
    have hcomp := ht4.comp_tendsto tendsto_neg_zero
    refine hcomp.trans_isBigO (IsBigO.of_bound 1 (Eventually.of_forall fun ε ↦ ?_))
    simp [norm_pow]
  refine (ht4.sub h4_neg).congr_left fun ε ↦ ?_
  rw [psiMinus_def, psiPlus_def, taylorWithinEval_univ_zero_four, taylorWithinEval_univ_zero_four,
    taylorWithinEval_univ_zero_three, taylorWithinEval_univ_zero_three]
  have h3 : (-ε) ^ 3 = -(ε ^ 3) := by ring
  have h4 : (-ε) ^ 4 = ε ^ 4 := by ring
  simp only [neg_sq, h3, h4]
  module

/-- Sum `ψ⁻ + ψ⁺ = 1/3 ε³ φ'''(0) + O(ε⁴)` for `C⁴` displacements. -/
theorem psiMinus_add_psiPlus_isBigO {φ : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hφ : ContDiff ℝ 4 φ) :
    (fun ε : ℝ ↦ psiMinus φ ε + psiPlus φ ε - ((1 / 3 : ℝ) * ε ^ 3) • iteratedDeriv 3 φ 0)
      =O[𝓝 0] fun ε ↦ ε ^ 4 :=
  (psiMinus_add_psiPlus_isLittleO hφ).isBigO

private theorem isBigO_bilinear_H (H : Matrix (Fin 2) (Fin 2) ℝ)
    {f g : ℝ → EuclideanSpace ℝ (Fin 2)} {a b : ℝ → ℝ}
    (hf : f =O[𝓝 0] a) (hg : g =O[𝓝 0] b) :
    (fun ε ↦ ⟪Matrix.toEuclideanLin H (f ε), g ε⟫_ℝ) =O[𝓝 0] fun ε ↦ a ε * b ε := by
  let L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    (Matrix.toEuclideanLin H).toContinuousLinearMap
  have hL : (fun ε ↦ L (f ε)) =O[𝓝 0] a := (L.isBigO_comp f (𝓝 0)).trans hf
  have hprod : (fun ε ↦ ‖L (f ε)‖ * ‖g ε‖) =O[𝓝 0] fun ε ↦ a ε * b ε :=
    hL.norm_left.mul hg.norm_left
  refine IsBigO.trans ?_ hprod
  refine IsBigO.of_bound 1 (Eventually.of_forall fun ε ↦ ?_)
  simp only [Real.norm_eq_abs, one_mul, abs_mul, abs_norm]
  exact abs_real_inner_le_norm (L (f ε)) (g ε)

private theorem isBigO_pow_of_le {m k : ℕ} (hk : m ≤ k) :
    (fun ε : ℝ ↦ ε ^ k) =O[𝓝 0] fun ε ↦ ε ^ m := by
  rcases eq_or_lt_of_le hk with rfl | hlt
  · exact isBigO_refl _ _
  · exact (isLittleO_pow_pow hlt).isBigO

private lemma bilinear_H_symm (H : Matrix (Fin 2) (Fin 2) ℝ) (hH : H.transpose = H)
    (u v : EuclideanSpace ℝ (Fin 2)) :
    ⟪Matrix.toEuclideanLin H u, v⟫_ℝ = ⟪Matrix.toEuclideanLin H v, u⟫_ℝ := by
  simp only [PiLp.inner_apply, Fin.sum_univ_two, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
    Matrix.mulVec, dotProduct, RCLike.inner_apply, conj_trivial]
  have h01 : H 1 0 = H 0 1 := congr_fun (congr_fun hH 0) 1
  rw [h01]
  ring

/-- Cancellation of `O(ε⁵)` cross-terms in `⟨H ψ⁻, ψ⁻⟩ + ⟨H ψ⁺, ψ⁺⟩` (Eq. 2.29 / line 377). -/
theorem psi_hess_symm_add_isBigO {φ : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hφ : ContDiff ℝ 4 φ) (H : Matrix (Fin 2) (Fin 2) ℝ)
    (hH : H.transpose = H) :
    (fun ε : ℝ ↦
      ⟪Matrix.toEuclideanLin H (psiMinus φ ε), psiMinus φ ε⟫_ℝ +
      ⟪Matrix.toEuclideanLin H (psiPlus φ ε), psiPlus φ ε⟫_ℝ -
      (1 / 2 : ℝ) * ε ^ 4 * ⟪Matrix.toEuclideanLin H (iteratedDeriv 2 φ 0),
        iteratedDeriv 2 φ 0⟫_ℝ) =O[𝓝 0] fun ε ↦ ε ^ 6 := by
  let d2 := iteratedDeriv 2 φ 0
  let d3 := iteratedDeriv 3 φ 0
  let d4 := iteratedDeriv 4 φ 0
  let errP : ℝ → EuclideanSpace ℝ (Fin 2) := fun ε ↦ φ ε - taylorWithinEval φ 4 Set.univ 0 ε
  let errM : ℝ → EuclideanSpace ℝ (Fin 2) :=
    fun ε ↦ φ (-ε) - taylorWithinEval φ 4 Set.univ 0 (-ε)
  let even : ℝ → EuclideanSpace ℝ (Fin 2) :=
    fun ε ↦ ((1 / 2 : ℝ) * ε ^ 2) • d2 + ((1 / 24 : ℝ) * ε ^ 4) • d4
  let odd : ℝ → EuclideanSpace ℝ (Fin 2) := fun ε ↦ ((1 / 6 : ℝ) * ε ^ 3) • d3
  let B : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ :=
    fun u v ↦ ⟪Matrix.toEuclideanLin H u, v⟫_ℝ
  have hB_symm : ∀ u v, B u v = B v u := bilinear_H_symm H hH
  have herrP : errP =O[𝓝 0] fun ε ↦ ε ^ 4 := by
    simpa [errP] using (taylor_isLittleO_univ (x₀ := (0 : ℝ)) hφ).isBigO
  have herrM : errM =O[𝓝 0] fun ε ↦ ε ^ 4 := by
    have hcomp := herrP.comp_tendsto tendsto_neg_zero
    refine hcomp.trans (IsBigO.of_bound 1 (Eventually.of_forall fun ε ↦ ?_))
    simp [norm_pow]
  have heven : even =O[𝓝 0] fun ε ↦ ε ^ 2 := by
    have h1 := isBigO_smul_pow (1 / 2 : ℝ) d2 2
    have h2 := (isBigO_smul_pow (1 / 24 : ℝ) d4 4).trans
      (isBigO_pow_of_le (m := 2) (k := 4) (by norm_num))
    exact h1.add h2
  have hodd : odd =O[𝓝 0] fun ε ↦ ε ^ 3 := isBigO_smul_pow (1 / 6 : ℝ) d3 3
  have h1 : (fun ε ↦ 2 * B (odd ε) (odd ε)) =O[𝓝 0] fun ε ↦ ε ^ 6 := by
    have h := (isBigO_bilinear_H H hodd hodd).const_mul_left 2
    refine h.congr_right fun ε ↦ by ring
  have h2 : (fun ε ↦ 2 * B (odd ε) (errP ε - errM ε)) =O[𝓝 0] fun ε ↦ ε ^ 6 := by
    have h := (isBigO_bilinear_H H hodd (herrP.sub herrM)).const_mul_left 2
    refine h.trans
      (isBigO_pow_of_le (m := 6) (k := 7) (by norm_num) |>.congr_left fun ε ↦ by ring)
  have h3 : (fun ε ↦ 2 * B (even ε) (errP ε + errM ε)) =O[𝓝 0] fun ε ↦ ε ^ 6 := by
    have h := (isBigO_bilinear_H H heven (herrP.add herrM)).const_mul_left 2
    refine h.congr_right fun ε ↦ by ring
  have h4 : (fun ε ↦ B (errP ε) (errP ε) + B (errM ε) (errM ε)) =O[𝓝 0] fun ε ↦ ε ^ 6 := by
    have h := (isBigO_bilinear_H H herrP herrP).add (isBigO_bilinear_H H herrM herrM)
    refine h.trans
      (isBigO_pow_of_le (m := 6) (k := 8) (by norm_num) |>.congr_left fun ε ↦ by ring)
  have h5 : (fun ε ↦ (1 / 12 : ℝ) * ε ^ 6 * B d2 d4 +
      (1 / 288 : ℝ) * ε ^ 8 * B d4 d4) =O[𝓝 0] fun ε ↦ ε ^ 6 := by
    have ha : (fun ε : ℝ ↦ (1 / 12 : ℝ) * ε ^ 6 * B d2 d4) =O[𝓝 0] fun ε ↦ ε ^ 6 := by
      refine IsBigO.of_bound (|(1 / 12 : ℝ) * B d2 d4|) (Eventually.of_forall fun ε ↦ ?_)
      rw [Real.norm_eq_abs, Real.norm_eq_abs,
        show (1 / 12 : ℝ) * ε ^ 6 * B d2 d4 = ((1 / 12 : ℝ) * B d2 d4) * ε ^ 6 by ring,
        abs_mul]
    have hb : (fun ε : ℝ ↦ (1 / 288 : ℝ) * ε ^ 8 * B d4 d4) =O[𝓝 0] fun ε ↦ ε ^ 6 := by
      have hc : (fun ε : ℝ ↦ ((1 / 288 : ℝ) * B d4 d4) * ε ^ 8) =O[𝓝 0] fun ε ↦ ε ^ 8 := by
        refine IsBigO.of_bound (|(1 / 288 : ℝ) * B d4 d4|) (Eventually.of_forall fun ε ↦ ?_)
        rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul]
      exact (hc.trans (isBigO_pow_of_le (m := 6) (k := 8) (by norm_num))).congr_left
        fun ε ↦ by ring
    exact ha.add hb
  have hsum := (((h1.add h2).add h3).add h4).add h5
  refine hsum.congr_left fun ε ↦ ?_
  have hp_eq : psiPlus φ ε = odd ε + even ε + errP ε := by
    rw [psiPlus_def]
    dsimp [odd, even, errP, d2, d3, d4]
    rw [taylorWithinEval_univ_zero_four, taylorWithinEval_univ_zero_three]
    module
  have hm_eq : psiMinus φ ε = odd ε - even ε - errM ε := by
    rw [psiMinus_def]
    dsimp [odd, even, errM, d2, d3, d4]
    rw [taylorWithinEval_univ_zero_four, taylorWithinEval_univ_zero_three]
    have hn3 : (-ε) ^ 3 = -(ε ^ 3) := by ring
    have hn4 : (-ε) ^ 4 = ε ^ 4 := by ring
    simp only [neg_sq, hn3, hn4]
    module
  have hBp : B (psiPlus φ ε) (psiPlus φ ε) =
      B (odd ε) (odd ε) + 2 * B (odd ε) (even ε) + 2 * B (odd ε) (errP ε) +
        B (even ε) (even ε) + 2 * B (even ε) (errP ε) + B (errP ε) (errP ε) := by
    rw [hp_eq]
    dsimp [B]
    simp only [map_add, inner_add_left, inner_add_right]
    have hs1 := hB_symm (odd ε) (even ε)
    have hs2 := hB_symm (odd ε) (errP ε)
    have hs3 := hB_symm (even ε) (errP ε)
    dsimp [B] at hs1 hs2 hs3
    linarith
  have hBm : B (psiMinus φ ε) (psiMinus φ ε) =
      B (odd ε) (odd ε) - 2 * B (odd ε) (even ε) - 2 * B (odd ε) (errM ε) +
        B (even ε) (even ε) + 2 * B (even ε) (errM ε) + B (errM ε) (errM ε) := by
    rw [hm_eq]
    dsimp [B]
    simp only [map_sub, inner_sub_left, inner_sub_right]
    have hs1 := hB_symm (odd ε) (even ε)
    have hs2 := hB_symm (odd ε) (errM ε)
    have hs3 := hB_symm (even ε) (errM ε)
    dsimp [B] at hs1 hs2 hs3
    linarith
  have hBee : B (even ε) (even ε) =
      (1 / 4 : ℝ) * ε ^ 4 * B d2 d2 + (1 / 24 : ℝ) * ε ^ 6 * B d2 d4 +
        (1 / 576 : ℝ) * ε ^ 8 * B d4 d4 := by
    dsimp [B, even]
    simp only [map_add, map_smul, inner_add_left, inner_add_right, real_inner_smul_left,
      real_inner_smul_right]
    have hs := hB_symm d2 d4
    dsimp [B] at hs
    rw [hs]
    ring
  have hBodd_diff : B (odd ε) (errP ε - errM ε) = B (odd ε) (errP ε) - B (odd ε) (errM ε) := by
    dsimp [B]; rw [inner_sub_right]
  have hBeven_sum : B (even ε) (errP ε + errM ε) =
      B (even ε) (errP ε) + B (even ε) (errM ε) := by
    dsimp [B]; rw [inner_add_right]
  dsimp [B] at hBp hBm hBee hBodd_diff hBeven_sum ⊢
  linarith

private lemma chainPotential_taylor2_isLittleO {kH n : ℝ} (hn : 0 < n)
    {a b : EuclideanSpace ℝ (Fin 2)} (hb : b ≠ 0) (hab : ‖b‖ < ‖a‖) :
    (fun y : EuclideanSpace ℝ (Fin 2) ↦
      chainPotential kH n a (b + y) - chainPotential kH n a b -
        ⟪chainPotentialGrad kH n a b, y⟫_ℝ -
        (1 / 2 : ℝ) * ⟪Matrix.toEuclideanLin (chainPotentialHess kH n a b) y, y⟫_ℝ) =o[𝓝 0]
      fun y ↦ ‖y‖ ^ 2 := by
  let h₀ := chainPotentialGrad kH n a b
  let H₀ := chainPotentialHess kH n a b
  let r : EuclideanSpace ℝ (Fin 2) → ℝ := fun y ↦
    chainPotential kH n a (b + y) - chainPotential kH n a b - ⟪h₀, y⟫_ℝ -
      (1 / 2 : ℝ) * ⟪Matrix.toEuclideanLin H₀ y, y⟫_ℝ
  have hH₀_symm : H₀.transpose = H₀ := chainPotentialHess_transpose kH n a b
  have hδ₀_pos : 0 < min (‖b‖ / 2) ((‖a‖ - ‖b‖) / 2) := by
    have hb_pos : 0 < ‖b‖ := norm_pos_iff.mpr hb
    have hab_pos : 0 < ‖a‖ - ‖b‖ := sub_pos.mpr hab
    exact lt_min (half_pos hb_pos) (half_pos hab_pos)
  let δ₀ : ℝ := min (‖b‖ / 2) ((‖a‖ - ‖b‖) / 2)
  have hderiv_r : ∀ y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) δ₀,
      HasFDerivAt r (innerSL ℝ (chainPotentialGrad kH n a (b + y) - h₀ -
        Matrix.toEuclideanLin H₀ y)) y := by
    intro y hy
    rw [mem_ball_zero_iff] at hy
    have hy1 : ‖y‖ < ‖b‖ / 2 := lt_of_lt_of_le hy (min_le_left _ _)
    have hy2 : ‖y‖ < (‖a‖ - ‖b‖) / 2 := lt_of_lt_of_le hy (min_le_right _ _)
    have hby_ne : b + y ≠ 0 := by
      intro heq
      have hnorm_y : ‖y‖ = ‖b‖ := by
        have hyb : y = -b := eq_neg_of_add_eq_zero_right heq
        rw [hyb, norm_neg]
      have hb_pos : 0 < ‖b‖ := norm_pos_iff.mpr hb
      linarith
    have hby_lt : ‖b + y‖ < ‖a‖ := by
      calc
        ‖b + y‖ ≤ ‖b‖ + ‖y‖ := norm_add_le b y
        _ < ‖b‖ + (‖a‖ - ‖b‖) / 2 := by linarith
        _ < ‖a‖ := by linarith [sub_pos.mpr hab]
    have hpot : HasFDerivAt (fun z ↦ chainPotential kH n a (b + z))
        (innerSL ℝ (chainPotentialGrad kH n a (b + y))) y := by
      have hshift : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ b + z)
          (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))) y :=
        ((hasFDerivAt_const b y).add (hasFDerivAt_id y)).congr_fderiv (by simp)
      exact ((hasFDerivAt_chainPotential hn hby_ne hby_lt).comp y hshift).congr_fderiv
        (by simp)
    have hlin : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ ⟪h₀, z⟫_ℝ) (innerSL ℝ h₀) y :=
      (innerSL ℝ h₀).hasFDerivAt
    have hquad : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦
        (1 / 2 : ℝ) * ⟪Matrix.toEuclideanLin H₀ z, z⟫_ℝ)
        (innerSL ℝ (Matrix.toEuclideanLin H₀ y)) y := by
      let L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
        (Matrix.toEuclideanLin H₀).toContinuousLinearMap
      have hinner : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ ⟪L z, z⟫_ℝ)
          ((fderivInnerCLM ℝ (L y, y)).comp (L.prod (ContinuousLinearMap.id ℝ _))) y :=
        L.hasFDerivAt.inner ℝ (hasFDerivAt_id y)
      have hmul := hinner.const_mul (1 / 2 : ℝ)
      have hclm : (1 / 2 : ℝ) •
          ((fderivInnerCLM ℝ (L y, y)).comp (L.prod (ContinuousLinearMap.id ℝ _))) =
          innerSL ℝ (Matrix.toEuclideanLin H₀ y) := by
        ext z
        simp only [smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
          ContinuousLinearMap.id_apply, fderivInnerCLM_apply, innerSL_apply_apply, smul_eq_mul]
        have hs : ⟪L y, z⟫_ℝ = ⟪L z, y⟫_ℝ := bilinear_H_symm H₀ hH₀_symm y z
        dsimp [L] at hs ⊢
        rw [← hs]
        ring
      rw [← hclm]
      exact hmul
    have hsub := ((hpot.sub (hasFDerivAt_const (chainPotential kH n a b) y)).sub hlin).sub hquad
    have hclm_sub : innerSL ℝ (chainPotentialGrad kH n a (b + y)) - 0 - innerSL ℝ h₀ -
        innerSL ℝ (Matrix.toEuclideanLin H₀ y) =
        innerSL ℝ (chainPotentialGrad kH n a (b + y) - h₀ - Matrix.toEuclideanLin H₀ y) := by
      ext z
      simp only [sub_apply, innerSL_apply_apply, inner_sub_left, sub_zero]
    rw [← hclm_sub]
    exact hsub
  have hshift0 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ b + z)
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)))
      (0 : EuclideanSpace ℝ (Fin 2)) :=
    ((hasFDerivAt_const b (0 : EuclideanSpace ℝ (Fin 2))).add (hasFDerivAt_id 0)).congr_fderiv
      (by simp)
  have hgrad0 : HasFDerivAt (chainPotentialGrad kH n a)
      ((Matrix.toEuclideanLin H₀).toContinuousLinearMap) (b + 0) := by
    rw [add_zero]
    exact hasFDerivAt_chainPotentialGrad hb hab
  have hg' : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ chainPotentialGrad kH n a (b + z))
      ((Matrix.toEuclideanLin H₀).toContinuousLinearMap) 0 :=
    (hgrad0.comp (0 : EuclideanSpace ℝ (Fin 2)) hshift0).congr_fderiv
      (ContinuousLinearMap.comp_id _)
  have ho := hg'.isLittleO
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  have ho_c : ∀ᶠ x in 𝓝 (0 : EuclideanSpace ℝ (Fin 2)),
      ‖chainPotentialGrad kH n a (b + x) - h₀ - Matrix.toEuclideanLin H₀ x‖ ≤ c * ‖x‖ := by
    have ho' := (Asymptotics.isLittleO_iff.mp ho) hc
    filter_upwards [ho'] with x hx
    simpa [h₀, H₀, add_zero, sub_zero] using hx
  rw [Metric.eventually_nhds_iff] at ho_c ⊢
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := ho_c
  refine ⟨min δ₀ δ₁, lt_min hδ₀_pos hδ₁_pos, fun y hy ↦ ?_⟩
  rw [dist_zero_right] at hy
  have hy_mem : y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) ‖y‖ := by
    rw [Metric.mem_closedBall, dist_zero_right]
  have h0_mem : (0 : EuclideanSpace ℝ (Fin 2)) ∈
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) ‖y‖ := by
    simp [norm_nonneg y]
  have hbound : ‖r y - r 0‖ ≤ (c * ‖y‖) * ‖y - 0‖ := by
    refine (convex_closedBall (0 : EuclideanSpace ℝ (Fin 2))
      ‖y‖).norm_image_sub_le_of_norm_hasFDerivWithin_le
      (f' := fun x ↦ innerSL ℝ (chainPotentialGrad kH n a (b + x) - h₀ -
        Matrix.toEuclideanLin H₀ x))
      ?_ ?_ h0_mem hy_mem
    · intro x hx
      rw [Metric.mem_closedBall, dist_zero_right] at hx
      have hx0 : x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) δ₀ := by
        rw [mem_ball_zero_iff]
        exact lt_of_le_of_lt hx (lt_of_lt_of_le hy (min_le_left _ _))
      exact (hderiv_r x hx0).hasFDerivWithinAt
    · intro x hx
      rw [Metric.mem_closedBall, dist_zero_right] at hx
      have hx1 : dist x 0 < δ₁ := by
        rw [dist_zero_right]
        exact lt_of_le_of_lt hx (lt_of_lt_of_le hy (min_le_right _ _))
      rw [innerSL_apply_norm]
      calc
        ‖chainPotentialGrad kH n a (b + x) - h₀ - Matrix.toEuclideanLin H₀ x‖ ≤ c * ‖x‖ :=
          hδ₁ hx1
        _ ≤ c * ‖y‖ := by gcongr
  have hr0 : r 0 = 0 := by
    simp [r, add_zero, inner_zero_right, map_zero, mul_zero, sub_self]
  rw [hr0, sub_zero, sub_zero] at hbound
  rw [norm_pow, Real.norm_of_nonneg (norm_nonneg y)]
  calc
    ‖r y‖ ≤ c * ‖y‖ * ‖y‖ := hbound
    _ = c * ‖y‖ ^ 2 := by ring

private lemma psi_isBigO_sq {φ : ℝ → EuclideanSpace ℝ (Fin 2)} (hφ : ContDiff ℝ 4 φ) :
    psiPlus φ =O[𝓝 0] (fun ε : ℝ ↦ ε ^ 2) ∧ psiMinus φ =O[𝓝 0] (fun ε : ℝ ↦ ε ^ 2) := by
  have heven : (fun ε : ℝ ↦ ((1 / 2 : ℝ) * ε ^ 2) • iteratedDeriv 2 φ 0 +
      ((1 / 24 : ℝ) * ε ^ 4) • iteratedDeriv 4 φ 0) =O[𝓝 0] fun ε ↦ ε ^ 2 :=
    (isBigO_smul_pow (1 / 2 : ℝ) (iteratedDeriv 2 φ 0) 2).add
      ((isBigO_smul_pow (1 / 24 : ℝ) (iteratedDeriv 4 φ 0) 4).trans
        (isBigO_pow_of_le (m := 2) (k := 4) (by norm_num)))
  have hodd : (fun ε : ℝ ↦ ((1 / 6 : ℝ) * ε ^ 3) • iteratedDeriv 3 φ 0) =O[𝓝 0]
      fun ε ↦ ε ^ 2 :=
    (isBigO_smul_pow (1 / 6 : ℝ) (iteratedDeriv 3 φ 0) 3).trans
      (isBigO_pow_of_le (m := 2) (k := 3) (by norm_num))
  have herrP : (fun ε ↦ φ ε - taylorWithinEval φ 4 Set.univ 0 ε) =O[𝓝 0] fun ε ↦ ε ^ 2 :=
    ((taylor_isLittleO_univ (x₀ := (0 : ℝ)) hφ).isBigO.congr_right fun ε ↦ by simp).trans
      (isBigO_pow_of_le (m := 2) (k := 4) (by norm_num))
  have herrM : (fun ε ↦ φ (-ε) - taylorWithinEval φ 4 Set.univ 0 (-ε)) =O[𝓝 0]
      fun ε ↦ ε ^ 2 := by
    have hc := (taylor_isLittleO_univ (x₀ := (0 : ℝ)) hφ).isBigO.comp_tendsto tendsto_neg_zero
    have hneg : (fun ε : ℝ ↦ (-ε - 0) ^ 4) =O[𝓝 0] fun ε ↦ ε ^ 2 := by
      refine (IsBigO.of_bound 1 (Eventually.of_forall fun ε ↦ ?_)).trans
        (isBigO_pow_of_le (m := 2) (k := 4) (by norm_num))
      simp [norm_pow]
    exact hc.trans hneg
  constructor
  · refine ((hodd.add heven).add herrP).congr_left fun ε ↦ ?_
    rw [psiPlus_def, taylorWithinEval_univ_zero_four, taylorWithinEval_univ_zero_three]
    module
  · refine ((hodd.sub heven).sub herrM).congr_left fun ε ↦ ?_
    rw [psiMinus_def, taylorWithinEval_univ_zero_four, taylorWithinEval_univ_zero_three]
    have hn3 : (-ε) ^ 3 = -(ε ^ 3) := by ring
    have hn4 : (-ε) ^ 4 = ε ^ 4 := by ring
    simp only [neg_sq, hn3, hn4]
    module

private lemma tendsto_psi_zero {φ : ℝ → EuclideanSpace ℝ (Fin 2)} (hφ : ContDiff ℝ 4 φ) :
    Tendsto (psiPlus φ) (𝓝 0) (𝓝 0) ∧ Tendsto (psiMinus φ) (𝓝 0) (𝓝 0) := by
  have hcont := hφ.continuous
  have hcomp : Continuous (fun ε : ℝ ↦ φ (-ε)) := hcont.comp continuous_neg
  have hp_eq : psiPlus φ = fun ε : ℝ ↦ φ ε - φ 0 - ε • deriv φ 0 := funext (psiPlus_def φ)
  have hm_eq : psiMinus φ = fun ε : ℝ ↦ φ 0 - φ (-ε) - ε • deriv φ 0 := funext (psiMinus_def φ)
  constructor
  · have hlim : Tendsto (fun ε : ℝ ↦ φ ε - φ 0 - ε • deriv φ 0) (𝓝 0)
        (𝓝 (φ 0 - φ 0 - (0 : ℝ) • deriv φ 0)) :=
      ((hcont.continuousAt.tendsto.sub (tendsto_const_nhds (x := φ 0))).sub
        (continuousAt_id.tendsto.smul (tendsto_const_nhds (x := deriv φ 0))))
    rw [hp_eq]
    simpa using hlim
  · have hlim : Tendsto (fun ε : ℝ ↦ φ 0 - φ (-ε) - ε • deriv φ 0) (𝓝 0)
        (𝓝 (φ 0 - φ (-0) - (0 : ℝ) • deriv φ 0)) :=
      (((tendsto_const_nhds (x := φ 0)).sub hcomp.continuousAt.tendsto).sub
        (continuousAt_id.tendsto.smul (tendsto_const_nhds (x := deriv φ 0))))
    rw [hm_eq]
    simpa using hlim

/-- Second-order Taylor average matching `thirdGradEnergy` to `o(ε⁴)` (Eq. 2.30 / line 382). -/
theorem thirdGradEnergy_taylor_avg_isLittleO {kH n : ℝ} (hn : 0 < n)
    {a b : EuclideanSpace ℝ (Fin 2)} (hb : b ≠ 0) (hab : ‖b‖ < ‖a‖)
    {φ : ℝ → EuclideanSpace ℝ (Fin 2)} (hφ : ContDiff ℝ 4 φ) :
    (fun ε : ℝ ↦
      (1 / 2 : ℝ) * (chainPotential kH n a (b + psiMinus φ ε) +
        chainPotential kH n a (b + psiPlus φ ε)) -
      thirdGradEnergy kH n a b (ε ^ 2 • iteratedDeriv 2 φ 0)
        (ε ^ 3 • iteratedDeriv 3 φ 0)) =o[𝓝 0] fun ε ↦ ε ^ 4 := by
  let h₀ := chainPotentialGrad kH n a b
  let H₀ := chainPotentialHess kH n a b
  let d2 := iteratedDeriv 2 φ 0
  let d3 := iteratedDeriv 3 φ 0
  let r : EuclideanSpace ℝ (Fin 2) → ℝ := fun y ↦
    chainPotential kH n a (b + y) - chainPotential kH n a b - ⟪h₀, y⟫_ℝ -
      (1 / 2 : ℝ) * ⟪Matrix.toEuclideanLin H₀ y, y⟫_ℝ
  have hr : r =o[𝓝 0] fun y ↦ ‖y‖ ^ 2 := chainPotential_taylor2_isLittleO hn hb hab
  obtain ⟨hp_big, hm_big⟩ := psi_isBigO_sq hφ
  obtain ⟨hp_tend, hm_tend⟩ := tendsto_psi_zero hφ
  have hp_sq : (fun ε ↦ ‖psiPlus φ ε‖ ^ 2) =O[𝓝 0] fun ε ↦ ε ^ 4 := by
    have h := (hp_big.norm_left.pow 2)
    refine h.congr_right fun ε ↦ by ring
  have hm_sq : (fun ε ↦ ‖psiMinus φ ε‖ ^ 2) =O[𝓝 0] fun ε ↦ ε ^ 4 := by
    have h := (hm_big.norm_left.pow 2)
    refine h.congr_right fun ε ↦ by ring
  have hrp : (fun ε ↦ r (psiPlus φ ε)) =o[𝓝 0] fun ε ↦ ε ^ 4 :=
    (hr.comp_tendsto hp_tend).trans_isBigO hp_sq
  have hrm : (fun ε ↦ r (psiMinus φ ε)) =o[𝓝 0] fun ε ↦ ε ^ 4 :=
    (hr.comp_tendsto hm_tend).trans_isBigO hm_sq
  have hr_avg : (fun ε ↦ (1 / 2 : ℝ) * (r (psiMinus φ ε) + r (psiPlus φ ε))) =o[𝓝 0]
      fun ε ↦ ε ^ 4 :=
    (hrm.add hrp).const_mul_left (1 / 2 : ℝ)
  have hlin_err : (fun ε ↦ (1 / 2 : ℝ) * ⟪h₀, psiMinus φ ε + psiPlus φ ε -
      ((1 / 3 : ℝ) * ε ^ 3) • d3⟫_ℝ) =o[𝓝 0] fun ε ↦ ε ^ 4 := by
    have hc := (innerSL ℝ h₀).isBigO_comp (fun ε ↦ psiMinus φ ε + psiPlus φ ε -
      ((1 / 3 : ℝ) * ε ^ 3) • d3) (𝓝 0)
    have hcomp := hc.trans_isLittleO (psiMinus_add_psiPlus_isLittleO hφ)
    exact (hcomp.const_mul_left (1 / 2 : ℝ)).congr_left fun ε ↦ by simp [innerSL_apply_apply]
  have hquad_err : (fun ε ↦ (1 / 4 : ℝ) * (⟪Matrix.toEuclideanLin H₀ (psiMinus φ ε),
      psiMinus φ ε⟫_ℝ + ⟪Matrix.toEuclideanLin H₀ (psiPlus φ ε), psiPlus φ ε⟫_ℝ -
      (1 / 2 : ℝ) * ε ^ 4 * ⟪Matrix.toEuclideanLin H₀ d2, d2⟫_ℝ)) =o[𝓝 0] fun ε ↦ ε ^ 4 := by
    have hbig := (psi_hess_symm_add_isBigO hφ H₀
      (chainPotentialHess_transpose kH n a b)).const_mul_left (1 / 4 : ℝ)
    exact hbig.trans_isLittleO (isLittleO_pow_pow (by norm_num : 4 < 6))
  have htot := (hr_avg.add hlin_err).add hquad_err
  refine htot.congr_left fun ε ↦ ?_
  rw [thirdGradEnergy_def]
  have hi1 : ⟪h₀, psiMinus φ ε + psiPlus φ ε - ((1 / 3 : ℝ) * ε ^ 3) • d3⟫_ℝ =
      ⟪h₀, psiMinus φ ε⟫_ℝ + ⟪h₀, psiPlus φ ε⟫_ℝ - (1 / 3 : ℝ) * ε ^ 3 * ⟪h₀, d3⟫_ℝ := by
    rw [inner_sub_right, inner_add_right, real_inner_smul_right]
  have hi2 : ⟪h₀, ε ^ 3 • d3⟫_ℝ = ε ^ 3 * ⟪h₀, d3⟫_ℝ := real_inner_smul_right _ _ _
  have hH2 : ⟪Matrix.toEuclideanLin H₀ (ε ^ 2 • d2), ε ^ 2 • d2⟫_ℝ =
      ε ^ 4 * ⟪Matrix.toEuclideanLin H₀ d2, d2⟫_ℝ := by
    rw [map_smul, real_inner_smul_left, real_inner_smul_right]
    ring
  dsimp [r]
  rw [hi1, hi2, hH2]
  ring

/-! ### 5. Spatial Integration by Parts and the Boussinesq Trick -/

private lemma rectangle_integral_eq_iterated {x₀ x₁ y₀ y₁ : ℝ} {φ : ℝ × ℝ → ℝ}
    (h_int : IntegrableOn φ ([[x₀, x₁]] ×ˢ [[y₀, y₁]])) :
    ∫ p in [[x₀, x₁]] ×ˢ [[y₀, y₁]], φ p =
      ∫ x in min x₀ x₁..max x₀ x₁, ∫ y in min y₀ y₁..max y₀ y₁, φ (x, y) := by
  have hx : min x₀ x₁ ≤ max x₀ x₁ := min_le_max
  have hy : min y₀ y₁ ≤ max y₀ y₁ := min_le_max
  have hrect : [[x₀, x₁]] ×ˢ [[y₀, y₁]] =
      Icc (min x₀ x₁) (max x₀ x₁) ×ˢ Icc (min y₀ y₁) (max y₀ y₁) := rfl
  rw [hrect] at h_int ⊢
  rw [Measure.volume_eq_prod] at h_int ⊢
  rw [setIntegral_prod φ h_int]
  have hinner : ∀ x : ℝ, ∫ y in Icc (min y₀ y₁) (max y₀ y₁), φ (x, y) =
      ∫ y in min y₀ y₁..max y₀ y₁, φ (x, y) := fun x ↦ by
    rw [intervalIntegral.integral_of_le hy]
    exact setIntegral_congr_set Ioc_ae_eq_Icc.symm
  simp_rw [hinner]
  rw [intervalIntegral.integral_of_le hx]
  exact setIntegral_congr_set Ioc_ae_eq_Icc.symm

private lemma restrict_rect_eq_restrict_interior (x₀ x₁ y₀ y₁ : ℝ) :
    (volume : Measure (ℝ × ℝ)).restrict ([[x₀, x₁]] ×ˢ [[y₀, y₁]]) =
      volume.restrict (Ioo (min x₀ x₁) (max x₀ x₁) ×ˢ Ioo (min y₀ y₁) (max y₀ y₁)) := by
  have h1 : (volume : Measure ℝ).restrict (Icc (min x₀ x₁) (max x₀ x₁)) =
      volume.restrict (Ioo (min x₀ x₁) (max x₀ x₁)) :=
    Measure.restrict_congr_set Ioo_ae_eq_Icc.symm
  have h2 : (volume : Measure ℝ).restrict (Icc (min y₀ y₁) (max y₀ y₁)) =
      volume.restrict (Ioo (min y₀ y₁) (max y₀ y₁)) :=
    Measure.restrict_congr_set Ioo_ae_eq_Icc.symm
  have hvol : (volume : Measure (ℝ × ℝ)) = volume.prod volume := Measure.volume_eq_prod ℝ ℝ
  calc
    (volume : Measure (ℝ × ℝ)).restrict ([[x₀, x₁]] ×ˢ [[y₀, y₁]])
        = (volume.prod volume).restrict
            (Icc (min x₀ x₁) (max x₀ x₁) ×ˢ Icc (min y₀ y₁) (max y₀ y₁)) := by
          rw [hvol]; rfl
    _ = ((volume : Measure ℝ).restrict (Icc (min x₀ x₁) (max x₀ x₁))).prod
            ((volume : Measure ℝ).restrict (Icc (min y₀ y₁) (max y₀ y₁))) :=
          (Measure.prod_restrict _ _).symm
    _ = ((volume : Measure ℝ).restrict (Ioo (min x₀ x₁) (max x₀ x₁))).prod
            ((volume : Measure ℝ).restrict (Ioo (min y₀ y₁) (max y₀ y₁))) := by rw [h1, h2]
    _ = (volume.prod volume).restrict
            (Ioo (min x₀ x₁) (max x₀ x₁) ×ˢ Ioo (min y₀ y₁) (max y₀ y₁)) :=
          Measure.prod_restrict _ _
    _ = volume.restrict (Ioo (min x₀ x₁) (max x₀ x₁) ×ˢ Ioo (min y₀ y₁) (max y₀ y₁)) := by
          rw [← hvol]

private lemma directional_divergence_zero {x₀ x₁ y₀ y₁ : ℝ}
    {a : EuclideanSpace ℝ (Fin 2)} {u v : ℝ × ℝ → EuclideanSpace ℝ (Fin 2)}
    {Du Dv : ℝ × ℝ → ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2)}
    (hu_cont : ContinuousOn u ([[x₀, x₁]] ×ˢ [[y₀, y₁]]))
    (hv_cont : ContinuousOn v ([[x₀, x₁]] ×ˢ [[y₀, y₁]]))
    (hu_diff : ∀ p ∈ Ioo (min x₀ x₁) (max x₀ x₁) ×ˢ Ioo (min y₀ y₁) (max y₀ y₁),
      HasFDerivAt u (Du p) p)
    (hv_diff : ∀ p ∈ Ioo (min x₀ x₁) (max x₀ x₁) ×ˢ Ioo (min y₀ y₁) (max y₀ y₁),
      HasFDerivAt v (Dv p) p)
    (h_bdry_x : ∀ y ∈ [[y₀, y₁]], ⟪u (x₀, y), v (x₀, y)⟫_ℝ = 0 ∧ ⟪u (x₁, y), v (x₁, y)⟫_ℝ = 0)
    (h_bdry_y : ∀ x ∈ [[x₀, x₁]], ⟪u (x, y₀), v (x, y₀)⟫_ℝ = 0 ∧ ⟪u (x, y₁), v (x, y₁)⟫_ℝ = 0)
    (h_int : IntegrableOn (fun p ↦ ⟪u p, Dv p (a 0, a 1)⟫_ℝ + ⟪Du p (a 0, a 1), v p⟫_ℝ)
      ([[x₀, x₁]] ×ˢ [[y₀, y₁]])) :
    ∫ p in [[x₀, x₁]] ×ˢ [[y₀, y₁]],
        (⟪u p, Dv p (a 0, a 1)⟫_ℝ + ⟪Du p (a 0, a 1), v p⟫_ℝ) = 0 := by
  let S : ℝ × ℝ → ℝ := fun p ↦ ⟪u p, v p⟫_ℝ
  let f : ℝ × ℝ → ℝ := fun p ↦ a 0 * S p
  let g : ℝ × ℝ → ℝ := fun p ↦ a 1 * S p
  let S' : ℝ × ℝ → ℝ × ℝ →L[ℝ] ℝ := fun p ↦
    (fderivInnerCLM ℝ (u p, v p)).comp ((Du p).prod (Dv p))
  let f' : ℝ × ℝ → ℝ × ℝ →L[ℝ] ℝ := fun p ↦ a 0 • S' p
  let g' : ℝ × ℝ → ℝ × ℝ →L[ℝ] ℝ := fun p ↦ a 1 • S' p
  have hx_eq : [[min x₀ x₁, max x₀ x₁]] = [[x₀, x₁]] := uIcc_of_le min_le_max
  have hy_eq : [[min y₀ y₁, max y₀ y₁]] = [[y₀, y₁]] := uIcc_of_le min_le_max
  have hmin_x : min (min x₀ x₁) (max x₀ x₁) = min x₀ x₁ := min_eq_left min_le_max
  have hmax_x : max (min x₀ x₁) (max x₀ x₁) = max x₀ x₁ := max_eq_right min_le_max
  have hmin_y : min (min y₀ y₁) (max y₀ y₁) = min y₀ y₁ := min_eq_left min_le_max
  have hmax_y : max (min y₀ y₁) (max y₀ y₁) = max y₀ y₁ := max_eq_right min_le_max
  have hS_cont : ContinuousOn S ([[x₀, x₁]] ×ˢ [[y₀, y₁]]) := hu_cont.inner hv_cont
  have hf_cont : ContinuousOn f ([[min x₀ x₁, max x₀ x₁]] ×ˢ [[min y₀ y₁, max y₀ y₁]]) := by
    rw [hx_eq, hy_eq]
    exact continuousOn_const.mul hS_cont
  have hg_cont : ContinuousOn g ([[min x₀ x₁, max x₀ x₁]] ×ˢ [[min y₀ y₁, max y₀ y₁]]) := by
    rw [hx_eq, hy_eq]
    exact continuousOn_const.mul hS_cont
  have hS_diff : ∀ p ∈ Ioo (min x₀ x₁) (max x₀ x₁) ×ˢ Ioo (min y₀ y₁) (max y₀ y₁),
      HasFDerivAt S (S' p) p :=
    fun p hp ↦ (hu_diff p hp).inner ℝ (hv_diff p hp)
  have hf_diff : ∀ p ∈ Ioo (min (min x₀ x₁) (max x₀ x₁)) (max (min x₀ x₁) (max x₀ x₁)) ×ˢ
      Ioo (min (min y₀ y₁) (max y₀ y₁)) (max (min y₀ y₁) (max y₀ y₁)),
      HasFDerivAt f (f' p) p := by
    intro p hp
    rw [hmin_x, hmax_x, hmin_y, hmax_y] at hp
    exact (hS_diff p hp).const_mul (a 0)
  have hg_diff : ∀ p ∈ Ioo (min (min x₀ x₁) (max x₀ x₁)) (max (min x₀ x₁) (max x₀ x₁)) ×ˢ
      Ioo (min (min y₀ y₁) (max y₀ y₁)) (max (min y₀ y₁) (max y₀ y₁)),
      HasFDerivAt g (g' p) p := by
    intro p hp
    rw [hmin_x, hmax_x, hmin_y, hmax_y] at hp
    exact (hS_diff p hp).const_mul (a 1)
  have hfg_eq : ∀ p : ℝ × ℝ, f' p (1, 0) + g' p (0, 1) =
      ⟪u p, Dv p (a 0, a 1)⟫_ℝ + ⟪Du p (a 0, a 1), v p⟫_ℝ := by
    intro p
    have ha_lin : a 0 • ((1 : ℝ), (0 : ℝ)) + a 1 • ((0 : ℝ), (1 : ℝ)) = (a 0, a 1) := by
      ext <;> simp
    have hadd := map_add (S' p) (a 0 • ((1 : ℝ), (0 : ℝ))) (a 1 • ((0 : ℝ), (1 : ℝ)))
    have hsmul1 : S' p (a 0 • ((1 : ℝ), (0 : ℝ))) = a 0 * S' p (1, 0) := by
      rw [map_smul, smul_eq_mul]
    have hsmul2 : S' p (a 1 • ((0 : ℝ), (1 : ℝ))) = a 1 * S' p (0, 1) := by
      rw [map_smul, smul_eq_mul]
    calc
      f' p (1, 0) + g' p (0, 1) = a 0 * S' p (1, 0) + a 1 * S' p (0, 1) := by
        simp [f', g', smul_apply, smul_eq_mul]
      _ = S' p (a 0 • (1, 0)) + S' p (a 1 • (0, 1)) := by rw [← hsmul1, ← hsmul2]
      _ = S' p (a 0 • (1, 0) + a 1 • (0, 1)) := hadd.symm
      _ = S' p (a 0, a 1) := by rw [ha_lin]
      _ = ⟪u p, Dv p (a 0, a 1)⟫_ℝ + ⟪Du p (a 0, a 1), v p⟫_ℝ := by
        simp [S', fderivInnerCLM_apply]
  have hi : IntegrableOn (fun p ↦ f' p (1, 0) + g' p (0, 1))
      ([[min x₀ x₁, max x₀ x₁]] ×ˢ [[min y₀ y₁, max y₀ y₁]]) := by
    rw [hx_eq, hy_eq]
    simp_rw [hfg_eq]
    exact h_int
  have hdiv := MeasureTheory.integral2_divergence_prod_of_hasFDerivAt f g f' g'
    (min x₀ x₁) (min y₀ y₁) (max x₀ x₁) (max y₀ y₁) hf_cont hg_cont hf_diff hg_diff hi
  have h_top : ∀ x ∈ [[min x₀ x₁, max x₀ x₁]], g (x, max y₀ y₁) = 0 := by
    intro x hx
    rw [hx_eq] at hx
    rcases max_choice y₀ y₁ with hmax | hmax <;> simp [g, S, hmax, (h_bdry_y x hx)]
  have h_bot : ∀ x ∈ [[min x₀ x₁, max x₀ x₁]], g (x, min y₀ y₁) = 0 := by
    intro x hx
    rw [hx_eq] at hx
    rcases min_choice y₀ y₁ with hmin | hmin <;> simp [g, S, hmin, (h_bdry_y x hx)]
  have h_right : ∀ y ∈ [[min y₀ y₁, max y₀ y₁]], f (max x₀ x₁, y) = 0 := by
    intro y hy
    rw [hy_eq] at hy
    rcases max_choice x₀ x₁ with hmax | hmax <;> simp [f, S, hmax, (h_bdry_x y hy)]
  have h_left : ∀ y ∈ [[min y₀ y₁, max y₀ y₁]], f (min x₀ x₁, y) = 0 := by
    intro y hy
    rw [hy_eq] at hy
    rcases min_choice x₀ x₁ with hmin | hmin <;> simp [f, S, hmin, (h_bdry_x y hy)]
  have hi1 : ∫ x in min x₀ x₁..max x₀ x₁, g (x, max y₀ y₁) = 0 := by
    rw [intervalIntegral.integral_of_le min_le_max]
    exact setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦
      h_top x (Set.uIoc_subset_uIcc (by rwa [Set.uIoc_of_le min_le_max]))
  have hi2 : ∫ x in min x₀ x₁..max x₀ x₁, g (x, min y₀ y₁) = 0 := by
    rw [intervalIntegral.integral_of_le min_le_max]
    exact setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦
      h_bot x (Set.uIoc_subset_uIcc (by rwa [Set.uIoc_of_le min_le_max]))
  have hi3 : ∫ y in min y₀ y₁..max y₀ y₁, f (max x₀ x₁, y) = 0 := by
    rw [intervalIntegral.integral_of_le min_le_max]
    exact setIntegral_eq_zero_of_forall_eq_zero fun y hy ↦
      h_right y (Set.uIoc_subset_uIcc (by rwa [Set.uIoc_of_le min_le_max]))
  have hi4 : ∫ y in min y₀ y₁..max y₀ y₁, f (min x₀ x₁, y) = 0 := by
    rw [intervalIntegral.integral_of_le min_le_max]
    exact setIntegral_eq_zero_of_forall_eq_zero fun y hy ↦
      h_left y (Set.uIoc_subset_uIcc (by rwa [Set.uIoc_of_le min_le_max]))
  rw [hi1, hi2, hi3, hi4] at hdiv
  norm_num at hdiv
  rw [rectangle_integral_eq_iterated h_int]
  simpa [hfg_eq] using hdiv

/-- Spatial integration by parts over a rectangle `[x₀, x₁] × [y₀, y₁]` showing that the
integral of `thirdGradEnergy` agrees with `secondGradEnergy` under vanishing boundary flux. -/
theorem integral2_thirdGradEnergy_eq_secondGradEnergy
    {x₀ x₁ y₀ y₁ kH n : ℝ} {a : EuclideanSpace ℝ (Fin 2)}
    {b gradAb : ℝ × ℝ → EuclideanSpace ℝ (Fin 2)}
    {Db DgradAb : ℝ × ℝ → ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2)}
    (hb_cont : ContinuousOn b ([[x₀, x₁]] ×ˢ [[y₀, y₁]]))
    (hgrad_cont : ContinuousOn gradAb ([[x₀, x₁]] ×ˢ [[y₀, y₁]]))
    (hb_diff : ∀ p ∈ Ioo (min x₀ x₁) (max x₀ x₁) ×ˢ Ioo (min y₀ y₁) (max y₀ y₁),
      HasFDerivAt b (Db p) p)
    (hgrad_diff : ∀ p ∈ Ioo (min x₀ x₁) (max x₀ x₁) ×ˢ Ioo (min y₀ y₁) (max y₀ y₁),
      HasFDerivAt gradAb (DgradAb p) p)
    (hb_ne : ∀ p ∈ [[x₀, x₁]] ×ˢ [[y₀, y₁]], b p ≠ 0)
    (hb_lt : ∀ p ∈ [[x₀, x₁]] ×ˢ [[y₀, y₁]], ‖b p‖ < ‖a‖)
    (h_dir : ∀ p ∈ Ioo (min x₀ x₁) (max x₀ x₁) ×ˢ Ioo (min y₀ y₁) (max y₀ y₁),
      Db p (a 0, a 1) = gradAb p)
    (h_bdry_x : ∀ y ∈ [[y₀, y₁]], gradAb (x₀, y) = 0 ∧ gradAb (x₁, y) = 0)
    (h_bdry_y : ∀ x ∈ [[x₀, x₁]], gradAb (x, y₀) = 0 ∧ gradAb (x, y₁) = 0)
    (h_int_div : IntegrableOn
      (fun p ↦ ⟪chainPotentialGrad kH n a (b p), DgradAb p (a 0, a 1)⟫_ℝ +
        ⟪Matrix.toEuclideanLin (chainPotentialHess kH n a (b p)) (gradAb p), gradAb p⟫_ℝ)
      ([[x₀, x₁]] ×ˢ [[y₀, y₁]]))
    (h_int_third : IntegrableOn
      (fun p ↦ thirdGradEnergy kH n a (b p) (gradAb p) (DgradAb p (a 0, a 1)))
      ([[x₀, x₁]] ×ˢ [[y₀, y₁]]))
    (h_int_second : IntegrableOn
      (fun p ↦ secondGradEnergy kH n a (b p) (gradAb p))
      ([[x₀, x₁]] ×ˢ [[y₀, y₁]])) :
    ∫ p in [[x₀, x₁]] ×ˢ [[y₀, y₁]],
        thirdGradEnergy kH n a (b p) (gradAb p) (DgradAb p (a 0, a 1)) =
      ∫ p in [[x₀, x₁]] ×ˢ [[y₀, y₁]],
        secondGradEnergy kH n a (b p) (gradAb p) := by
  let R := [[x₀, x₁]] ×ˢ [[y₀, y₁]]
  let O := Ioo (min x₀ x₁) (max x₀ x₁) ×ˢ Ioo (min y₀ y₁) (max y₀ y₁)
  let u : ℝ × ℝ → EuclideanSpace ℝ (Fin 2) := fun p ↦ chainPotentialGrad kH n a (b p)
  let Du : ℝ × ℝ → ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) := fun p ↦
    (Matrix.toEuclideanLin (chainPotentialHess kH n a (b p))).toContinuousLinearMap.comp (Db p)
  have hu_cont : ContinuousOn u R := fun p hp ↦
    ((hasFDerivAt_chainPotentialGrad (hb_ne p hp) (hb_lt p hp)).continuousAt.comp_continuousWithinAt
      (hb_cont p hp))
  have hu_diff : ∀ p ∈ O, HasFDerivAt u (Du p) p := by
    intro p hp
    have hp_rect : p ∈ R := ⟨Ioo_subset_Icc_self hp.1, Ioo_subset_Icc_self hp.2⟩
    exact (hasFDerivAt_chainPotentialGrad (hb_ne p hp_rect) (hb_lt p hp_rect)).comp p
      (hb_diff p hp)
  have hae_eq : (fun p ↦ ⟪chainPotentialGrad kH n a (b p), DgradAb p (a 0, a 1)⟫_ℝ +
        ⟪Matrix.toEuclideanLin (chainPotentialHess kH n a (b p)) (gradAb p), gradAb p⟫_ℝ) =ᵐ[
      (volume : Measure (ℝ × ℝ)).restrict R]
      fun p ↦ ⟪u p, DgradAb p (a 0, a 1)⟫_ℝ + ⟪Du p (a 0, a 1), gradAb p⟫_ℝ := by
    have hO_meas : MeasurableSet O := measurableSet_Ioo.prod measurableSet_Ioo
    have hae_mem : ∀ᵐ p ∂(volume : Measure (ℝ × ℝ)).restrict R, p ∈ O := by
      rw [restrict_rect_eq_restrict_interior]
      exact ae_restrict_mem hO_meas
    filter_upwards [hae_mem] with p hp
    simp only [u, Du, ContinuousLinearMap.comp_apply, LinearMap.coe_toContinuousLinearMap',
      h_dir p hp]
  have h_int_u : IntegrableOn
      (fun p ↦ ⟪u p, DgradAb p (a 0, a 1)⟫_ℝ + ⟪Du p (a 0, a 1), gradAb p⟫_ℝ) R :=
    h_int_div.congr_fun_ae hae_eq
  have hbx : ∀ y ∈ [[y₀, y₁]], ⟪u (x₀, y), gradAb (x₀, y)⟫_ℝ = 0 ∧
      ⟪u (x₁, y), gradAb (x₁, y)⟫_ℝ = 0 := fun y hy ↦ by
    obtain ⟨h0, h1⟩ := h_bdry_x y hy
    simp [h0, h1]
  have hby : ∀ x ∈ [[x₀, x₁]], ⟪u (x, y₀), gradAb (x, y₀)⟫_ℝ = 0 ∧
      ⟪u (x, y₁), gradAb (x, y₁)⟫_ℝ = 0 := fun x hx ↦ by
    obtain ⟨h0, h1⟩ := h_bdry_y x hx
    simp [h0, h1]
  have hzero_u := directional_divergence_zero hu_cont hgrad_cont hu_diff hgrad_diff hbx hby h_int_u
  have hzero_div : ∫ p in R,
      (⟪chainPotentialGrad kH n a (b p), DgradAb p (a 0, a 1)⟫_ℝ +
        ⟪Matrix.toEuclideanLin (chainPotentialHess kH n a (b p)) (gradAb p), gradAb p⟫_ℝ) = 0 := by
    have hR_meas : MeasurableSet R := measurableSet_uIcc.prod measurableSet_uIcc
    rw [setIntegral_congr_ae hR_meas ((ae_restrict_iff' hR_meas).mp hae_eq)]
    exact hzero_u
  have hsub : ∫ p in R,
      (thirdGradEnergy kH n a (b p) (gradAb p) (DgradAb p (a 0, a 1)) -
        secondGradEnergy kH n a (b p) (gradAb p)) = 0 := by
    have hpt : ∀ p, thirdGradEnergy kH n a (b p) (gradAb p) (DgradAb p (a 0, a 1)) -
        secondGradEnergy kH n a (b p) (gradAb p) =
        (1 / 6 : ℝ) * (⟪chainPotentialGrad kH n a (b p), DgradAb p (a 0, a 1)⟫_ℝ +
          ⟪Matrix.toEuclideanLin (chainPotentialHess kH n a (b p)) (gradAb p), gradAb p⟫_ℝ) := by
      intro p
      rw [thirdGradEnergy_def, secondGradEnergy_def]
      ring
    simp_rw [hpt, integral_const_mul, hzero_div, mul_zero]
  rw [integral_sub h_int_third h_int_second] at hsub
  exact sub_eq_zero.mp hsub

/-- Boussinesq trick on the space-time action integral `[t₀, t₁] × [[x₀, x₁]] ×ˢ [[y₀, y₁]]`:
under `∂_t v = H ∂_a(Fa)` and vanishing space-time boundary flux, the action of the
second-gradient Lagrangian equals that of `boussinesqLagrangian`. -/
theorem boussinesq_action_identity
    {t₀ t₁ x₀ x₁ y₀ y₁ ρ₀ kH n : ℝ} {a : EuclideanSpace ℝ (Fin 2)}
    {v b gradAb FdotA dtV dtGradAb : ℝ → ℝ × ℝ → EuclideanSpace ℝ (Fin 2)}
    {Dv DFdotA : ℝ → ℝ × ℝ → ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2)}
    (ht_v : ∀ p ∈ [[x₀, x₁]] ×ˢ [[y₀, y₁]], ∀ t ∈ [[t₀, t₁]],
      HasDerivAt (fun s ↦ v s p) (dtV t p) t)
    (ht_grad : ∀ p ∈ [[x₀, x₁]] ×ˢ [[y₀, y₁]], ∀ t ∈ [[t₀, t₁]],
      HasDerivAt (fun s ↦ gradAb s p) (dtGradAb t p) t)
    (hx_v_cont : ∀ t ∈ [[t₀, t₁]], ContinuousOn (v t) ([[x₀, x₁]] ×ˢ [[y₀, y₁]]))
    (hx_Fdot_cont : ∀ t ∈ [[t₀, t₁]], ContinuousOn (FdotA t) ([[x₀, x₁]] ×ˢ [[y₀, y₁]]))
    (hx_v_diff : ∀ t ∈ [[t₀, t₁]],
      ∀ p ∈ Ioo (min x₀ x₁) (max x₀ x₁) ×ˢ Ioo (min y₀ y₁) (max y₀ y₁),
      HasFDerivAt (v t) (Dv t p) p)
    (hx_Fdot_diff : ∀ t ∈ [[t₀, t₁]],
      ∀ p ∈ Ioo (min x₀ x₁) (max x₀ x₁) ×ˢ Ioo (min y₀ y₁) (max y₀ y₁),
      HasFDerivAt (FdotA t) (DFdotA t p) p)
    (h_dir_v : ∀ t ∈ [[t₀, t₁]],
      ∀ p ∈ Ioo (min x₀ x₁) (max x₀ x₁) ×ˢ Ioo (min y₀ y₁) (max y₀ y₁),
      Dv t p (a 0, a 1) = FdotA t p)
    (h_dir_Fdot : ∀ t ∈ [[t₀, t₁]],
      ∀ p ∈ Ioo (min x₀ x₁) (max x₀ x₁) ×ˢ Ioo (min y₀ y₁) (max y₀ y₁),
      DFdotA t p (a 0, a 1) = dtGradAb t p)
    (h_eom : ∀ t ∈ [[t₀, t₁]], ∀ p ∈ [[x₀, x₁]] ×ˢ [[y₀, y₁]],
      dtV t p = Matrix.toEuclideanLin (chainPotentialHess kH n a (b t p)) (gradAb t p))
    (h_bdry_t : ∀ p ∈ [[x₀, x₁]] ×ˢ [[y₀, y₁]],
      ⟪v t₀ p, gradAb t₀ p⟫_ℝ = 0 ∧ ⟪v t₁ p, gradAb t₁ p⟫_ℝ = 0)
    (h_bdry_x : ∀ t ∈ [[t₀, t₁]], ∀ y ∈ [[y₀, y₁]],
      ⟪v t (x₀, y), FdotA t (x₀, y)⟫_ℝ = 0 ∧ ⟪v t (x₁, y), FdotA t (x₁, y)⟫_ℝ = 0)
    (h_bdry_y : ∀ t ∈ [[t₀, t₁]], ∀ x ∈ [[x₀, x₁]],
      ⟪v t (x, y₀), FdotA t (x, y₀)⟫_ℝ = 0 ∧ ⟪v t (x, y₁), FdotA t (x, y₁)⟫_ℝ = 0)
    (h_int_swap1 : Integrable (Function.uncurry fun t p ↦ ⟪dtV t p, gradAb t p⟫_ℝ)
      ((volume.restrict (Ι t₀ t₁)).prod (volume.restrict ([[x₀, x₁]] ×ˢ [[y₀, y₁]]))))
    (h_int_swap2 : Integrable (Function.uncurry fun t p ↦ ⟪v t p, dtGradAb t p⟫_ℝ)
      ((volume.restrict (Ι t₀ t₁)).prod (volume.restrict ([[x₀, x₁]] ×ˢ [[y₀, y₁]]))))
    (h_int_sp : ∀ t ∈ [[t₀, t₁]], IntegrableOn
      (fun p ↦ ⟪v t p, DFdotA t p (a 0, a 1)⟫_ℝ + ⟪Dv t p (a 0, a 1), FdotA t p⟫_ℝ)
      ([[x₀, x₁]] ×ˢ [[y₀, y₁]]))
    (h_int_t_lhs : IntervalIntegrable (fun t ↦ ∫ p in [[x₀, x₁]] ×ˢ [[y₀, y₁]],
      (kineticEnergyDensity ρ₀ (v t p) - ρ₀ * secondGradEnergy kH n a (b t p) (gradAb t p)))
      volume t₀ t₁)
    (h_int_t_rhs : IntervalIntegrable (fun t ↦ ∫ p in [[x₀, x₁]] ×ˢ [[y₀, y₁]],
      boussinesqLagrangian ρ₀ kH n a (v t p) (b t p) (FdotA t p)) volume t₀ t₁)
    (h_int_t_hess : IntervalIntegrable (fun t ↦ ∫ p in [[x₀, x₁]] ×ˢ [[y₀, y₁]],
      ⟪Matrix.toEuclideanLin (chainPotentialHess kH n a (b t p)) (gradAb t p), gradAb t p⟫_ℝ)
      volume t₀ t₁)
    (h_int_t_fdot : IntervalIntegrable (fun t ↦ ∫ p in [[x₀, x₁]] ×ˢ [[y₀, y₁]],
      ‖FdotA t p‖ ^ 2) volume t₀ t₁)
    (h_int_lhs : ∀ t ∈ [[t₀, t₁]], IntegrableOn (fun p ↦
      kineticEnergyDensity ρ₀ (v t p) - ρ₀ * secondGradEnergy kH n a (b t p) (gradAb t p))
      ([[x₀, x₁]] ×ˢ [[y₀, y₁]]))
    (h_int_rhs : ∀ t ∈ [[t₀, t₁]], IntegrableOn (fun p ↦
      boussinesqLagrangian ρ₀ kH n a (v t p) (b t p) (FdotA t p))
      ([[x₀, x₁]] ×ˢ [[y₀, y₁]]))
    (h_int_hess : ∀ t ∈ [[t₀, t₁]], IntegrableOn (fun p ↦
      ⟪Matrix.toEuclideanLin (chainPotentialHess kH n a (b t p)) (gradAb t p), gradAb t p⟫_ℝ)
      ([[x₀, x₁]] ×ˢ [[y₀, y₁]]))
    (h_int_fdot : ∀ t ∈ [[t₀, t₁]], IntegrableOn (fun p ↦ ‖FdotA t p‖ ^ 2)
      ([[x₀, x₁]] ×ˢ [[y₀, y₁]])) :
    (∫ t in t₀..t₁, ∫ p in [[x₀, x₁]] ×ˢ [[y₀, y₁]],
        (kineticEnergyDensity ρ₀ (v t p) - ρ₀ * secondGradEnergy kH n a (b t p) (gradAb t p))) =
      ∫ t in t₀..t₁, ∫ p in [[x₀, x₁]] ×ˢ [[y₀, y₁]],
        boussinesqLagrangian ρ₀ kH n a (v t p) (b t p) (FdotA t p) := by
  let R := [[x₀, x₁]] ×ˢ [[y₀, y₁]]
  let O := Ioo (min x₀ x₁) (max x₀ x₁) ×ˢ Ioo (min y₀ y₁) (max y₀ y₁)
  have hR_meas : MeasurableSet R := measurableSet_uIcc.prod measurableSet_uIcc
  have hO_meas : MeasurableSet O := measurableSet_Ioo.prod measurableSet_Ioo
  have h_eom_int : (∫ t in t₀..t₁, ∫ p in R,
        ⟪Matrix.toEuclideanLin (chainPotentialHess kH n a (b t p)) (gradAb t p), gradAb t p⟫_ℝ) =
      ∫ t in t₀..t₁, ∫ p in R, ⟪dtV t p, gradAb t p⟫_ℝ := by
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    refine setIntegral_congr_fun hR_meas fun p hp ↦ ?_
    rw [← h_eom t ht p hp]
  have hae1 : ∀ᵐ p ∂volume.restrict R,
      IntervalIntegrable (fun t ↦ ⟪dtV t p, gradAb t p⟫_ℝ) volume t₀ t₁ := by
    filter_upwards [h_int_swap1.prod_left_ae] with p hp
    exact intervalIntegrable_iff.mpr hp
  have hae2 : ∀ᵐ p ∂volume.restrict R,
      IntervalIntegrable (fun t ↦ ⟪v t p, dtGradAb t p⟫_ℝ) volume t₀ t₁ := by
    filter_upwards [h_int_swap2.prod_left_ae] with p hp
    exact intervalIntegrable_iff.mpr hp
  have h_ftc_ae : (fun p ↦ ∫ t in t₀..t₁, ⟪dtV t p, gradAb t p⟫_ℝ) =ᵐ[volume.restrict R]
      fun p ↦ -(∫ t in t₀..t₁, ⟪v t p, dtGradAb t p⟫_ℝ) := by
    filter_upwards [ae_restrict_mem hR_meas, hae1, hae2] with p hp hi1 hi2
    have hderiv : ∀ t ∈ [[t₀, t₁]], HasDerivAt (fun s ↦ ⟪v s p, gradAb s p⟫_ℝ)
        (⟪v t p, dtGradAb t p⟫_ℝ + ⟪dtV t p, gradAb t p⟫_ℝ) t :=
      fun t ht ↦ (ht_v p hp t ht).inner ℝ (ht_grad p hp t ht)
    have hsub := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hi2.add hi1)
    obtain ⟨hb0, hb1⟩ := h_bdry_t p hp
    rw [hb0, hb1, sub_zero, intervalIntegral.integral_add hi2 hi1] at hsub
    linarith
  have h_swap1 := MeasureTheory.intervalIntegral_integral_swap h_int_swap1
  have h_swap2 := MeasureTheory.intervalIntegral_integral_swap h_int_swap2
  have h_time_ibp : (∫ t in t₀..t₁, ∫ p in R, ⟪dtV t p, gradAb t p⟫_ℝ) =
      -(∫ t in t₀..t₁, ∫ p in R, ⟪v t p, dtGradAb t p⟫_ℝ) := by
    rw [h_swap1, setIntegral_congr_ae hR_meas ((ae_restrict_iff' hR_meas).mp h_ftc_ae),
      integral_neg, ← h_swap2]
  have h_space_ibp : ∀ t ∈ [[t₀, t₁]],
      -(∫ p in R, ⟪v t p, dtGradAb t p⟫_ℝ) = ∫ p in R, ‖FdotA t p‖ ^ 2 := by
    intro t ht
    have hae_sp : (fun p ↦ ⟪v t p, DFdotA t p (a 0, a 1)⟫_ℝ + ⟪Dv t p (a 0, a 1), FdotA t p⟫_ℝ) =ᵐ[
        (volume : Measure (ℝ × ℝ)).restrict R]
        fun p ↦ ⟪v t p, dtGradAb t p⟫_ℝ + ‖FdotA t p‖ ^ 2 := by
      have hae_mem : ∀ᵐ p ∂(volume : Measure (ℝ × ℝ)).restrict R, p ∈ O := by
        rw [restrict_rect_eq_restrict_interior]
        exact ae_restrict_mem hO_meas
      filter_upwards [hae_mem] with p hp
      rw [h_dir_Fdot t ht p hp, h_dir_v t ht p hp, real_inner_self_eq_norm_sq]
    have hzero := directional_divergence_zero (hx_v_cont t ht) (hx_Fdot_cont t ht)
      (hx_v_diff t ht) (hx_Fdot_diff t ht) (h_bdry_x t ht) (h_bdry_y t ht) (h_int_sp t ht)
    rw [setIntegral_congr_ae hR_meas ((ae_restrict_iff' hR_meas).mp hae_sp)] at hzero
    have h_int_vt : IntegrableOn (fun p ↦ ⟪v t p, dtGradAb t p⟫_ℝ) R := by
      have hsub : IntegrableOn (fun p ↦ ⟪v t p, dtGradAb t p⟫_ℝ + ‖FdotA t p‖ ^ 2) R :=
        (h_int_sp t ht).congr_fun_ae hae_sp
      convert hsub.sub (h_int_fdot t ht) using 1
      ext p
      simp
    rw [integral_add h_int_vt (h_int_fdot t ht)] at hzero
    linarith
  have h_quad_eq : (∫ t in t₀..t₁, ∫ p in R,
        ⟪Matrix.toEuclideanLin (chainPotentialHess kH n a (b t p)) (gradAb t p), gradAb t p⟫_ℝ) =
      ∫ t in t₀..t₁, ∫ p in R, ‖FdotA t p‖ ^ 2 := by
    rw [h_eom_int, h_time_ibp, ← intervalIntegral.integral_neg]
    exact intervalIntegral.integral_congr h_space_ibp
  have hdiff : (∫ t in t₀..t₁, ∫ p in R,
        (kineticEnergyDensity ρ₀ (v t p) - ρ₀ * secondGradEnergy kH n a (b t p) (gradAb t p))) -
      (∫ t in t₀..t₁, ∫ p in R,
        boussinesqLagrangian ρ₀ kH n a (v t p) (b t p) (FdotA t p)) = 0 := by
    rw [← intervalIntegral.integral_sub h_int_t_lhs h_int_t_rhs]
    have hinner : ∀ t ∈ [[t₀, t₁]],
        (∫ p in R, (kineticEnergyDensity ρ₀ (v t p) -
            ρ₀ * secondGradEnergy kH n a (b t p) (gradAb t p))) -
          (∫ p in R, boussinesqLagrangian ρ₀ kH n a (v t p) (b t p) (FdotA t p)) =
        ((1 / 24 : ℝ) * ρ₀) *
          ((∫ p in R, ⟪Matrix.toEuclideanLin (chainPotentialHess kH n a (b t p))
            (gradAb t p), gradAb t p⟫_ℝ) - ∫ p in R, ‖FdotA t p‖ ^ 2) := by
      intro t ht
      rw [← integral_sub (h_int_lhs t ht) (h_int_rhs t ht),
        ← integral_sub (h_int_hess t ht) (h_int_fdot t ht), ← integral_const_mul]
      refine setIntegral_congr_fun hR_meas fun p _ ↦ ?_
      rw [kineticEnergyDensity_def, secondGradEnergy_def, boussinesqLagrangian_def,
        boussinesqKinetic_def]
      ring
    rw [intervalIntegral.integral_congr hinner, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_sub h_int_t_hess h_int_t_fdot, h_quad_eq, sub_self, mul_zero]
  exact sub_eq_zero.mp hdiff

/-- Non-negativity of the multi-direction regularized kinetic energy `stackKinetic2D`. -/
theorem stackKinetic2D_nonneg {m : ℕ} {ρ₀ : ℝ} (hρ : 0 ≤ ρ₀)
    (v : EuclideanSpace ℝ (Fin 2)) (FdotA : Fin m → EuclideanSpace ℝ (Fin 2)) :
    0 ≤ stackKinetic2D ρ₀ v FdotA := by
  rw [stackKinetic2D_def]
  have hsum : 0 ≤ ∑ i : Fin m, ‖FdotA i‖ ^ 2 := Finset.sum_nonneg fun i _ ↦ sq_nonneg _
  positivity

/-- Non-negativity of the multi-direction potential energy `stackPotential2D`. -/
theorem stackPotential2D_nonneg {m : ℕ} {ρ₀ kH n : ℝ} (hρ : 0 ≤ ρ₀) (hkH : 0 ≤ kH)
    (hn : -1 < n) (a b : Fin m → EuclideanSpace ℝ (Fin 2)) :
    0 ≤ stackPotential2D ρ₀ kH n a b := by
  rw [stackPotential2D_def]
  have hsum : 0 ≤ ∑ i : Fin m, chainPotential kH n (a i) (b i) := by
    refine Finset.sum_nonneg fun i _ ↦ ?_
    rw [chainPotential_def, compression_def]
    have hcomp : 0 ≤ max (‖a i‖ - ‖b i‖) 0 := le_max_right _ _
    have hn1 : 0 < n + 1 := by linarith
    positivity
  positivity

end Papers.arxiv_2610_31738
