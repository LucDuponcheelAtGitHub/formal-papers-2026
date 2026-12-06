module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jorge P. Arpasi, "The importance of the
   change-of-variables integration technique in deriving the PDFs of important probability
   distributions", arXiv:2609.30529 (v1), https://arxiv.org/abs/2609.30529. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Density
public import Mathlib.Probability.Distributions.Gamma
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic
public import TauCeti.Probability.Distributions.ChiSquared.Basic
public import TauCeti.Probability.Distributions.Gaussian.Cdf
public import TauCeti.Probability.Distributions.Gaussian.ChiSquared

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Papers.arxiv_2609_30529.ChangeOfVariables

/-!
# Probability Density Functions of the Chi-Squared Distribution

Formalization of Section 4 of Jorge Pedraza Arpasi, *The importance of the change-of-variables
integration technique in deriving the PDFs of important probability distributions*
(`arXiv:2609.30529v1`). All results are proved in Lean 4 under standard Lean axioms.

## Main declarations and source correspondence

- `n = 1` (`eq:chi1`, `change.tex:307-321`): `chiSquared_n1_cdf`, `chiSquared_n1_cdf_of_neg`,
  `chiSquared_n1_hasDerivAt_cdf`, `chiSquared_n1_formula_eq_chiSquaredPDFReal`,
  `hasPDF_sq_gaussian`.
- `n = 2` (`eq:chi2`, `change.tex:323-355`): `chiSquared_n2_cdf_disk`, `chiSquared_n2_cdf_polar`,
  `chiSquared_n2_hasDerivAt_cdf`, `chiSquared_n2_formula_eq_chiSquaredPDFReal`,
  `hasPDF_sum_sq_two_gaussian`.
- `n = 3` (`eq:spherical`, `eq:chi3`, `change.tex:357-404`): `sphericalMap`, `sphericalMap_def`,
  `sphericalMap_apply`, `sphericalMap_norm_sq`, `sphericalFDeriv`, `sphericalFDeriv_def`,
  `sphericalFDeriv_apply`, `hasFDerivAt_sphericalMap`, `det_fderiv_sphericalMap`,
  `sphericalMap_injOn`, `sphericalMap_image_ball`, `integral_ball_spherical`,
  `chiSquared_n3_cdf_ball`, `chiSquared_n3_cdf_spherical`, `chiSquared_n3_hasDerivAt_cdf`,
  `chiSquared_n3_formula_eq_chiSquaredPDFReal`, `hasPDF_sum_sq_three_gaussian`.
- General `n` & Table 1 (`eq:chipdf`, `eq:chipdf1`, `tab:chi`, `change.tex:410-453`):
  `gamma_scaled_integral`, `integral_gammaPDFReal_eq_one`,
  `chiSquaredPDFReal_eq_gammaPDFReal_half`, `hasPDF_sum_sq_gaussian`,
  `chiSquaredPDFReal_one`..`chiSquaredPDFReal_six`.
-/

public section

namespace Papers.arxiv_2609_30529

noncomputable section

open MeasureTheory Measure ProbabilityTheory Set Filter TauCeti.Probability
open scoped ENNReal Real Topology Interval

/-! ## Shared Helpers -/

private theorem integrable_chiSquaredPDFReal {k : ℝ} (hk : 0 < k) :
    Integrable (chiSquaredPDFReal k) := by
  rw [show chiSquaredPDFReal k = gammaPDFReal (k / 2) (1 / 2) from
    funext (chiSquaredPDFReal_eq_gammaPDFReal k)]
  exact integrable_gammaPDFReal (half_pos hk) one_half_pos

private theorem hasPDF_chiSquared_of_cdf {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {U : Ω → ℝ} (hU : AEMeasurable U P) (hU_nonneg : ∀ ω, 0 ≤ U ω)
    {k : ℝ} (hk : 0 < k) (F : ℝ → ℝ) (hF0 : F 0 = 0) (hF_cont : ContinuousOn F (Set.Ici 0))
    (hF_deriv : ∀ u, 0 < u → HasDerivAt F (chiSquaredPDFReal k u) u)
    (hcdf_nonneg : ∀ {u}, 0 ≤ u → P.real {ω | U ω ≤ u} = F u) :
    HasPDF U P volume ∧ pdf U P volume =ᵐ[volume] chiSquaredPDF k := by
  have := (Measure.isProbabilityMeasure_map_iff hU).mpr inferInstance
  have := isProbabilityMeasure_chiSquaredMeasure hk.le
  have hint := integrable_chiSquaredPDFReal hk
  have hchi_wd := chiSquaredMeasure_eq_withDensity hk
  have hcdf_eq : cdf (P.map U) = cdf (chiSquaredMeasure k) := by
    ext x
    rw [cdf_eq_real, cdf_eq_real, map_measureReal_apply_of_aemeasurable hU measurableSet_Iic,
      show U ⁻¹' Set.Iic x = {ω | U ω ≤ x} from rfl, hchi_wd,
      show volume.withDensity (chiSquaredPDF k) =
        volume.withDensity (fun t ↦ ENNReal.ofReal (chiSquaredPDFReal k t)) from by
        congr 1; exact funext (chiSquaredPDF_eq_ofReal k),
      measureReal_withDensity_ofReal (ae_of_all _ (chiSquaredPDFReal_nonneg hk.le))
        measurableSet_Iic hint.aemeasurable.restrict]
    have hIic0 : ∫ t in Set.Iic (0 : ℝ), chiSquaredPDFReal k t = 0 := by
      rw [integral_Iic_eq_integral_Iio, setIntegral_congr_fun measurableSet_Iio
        (fun t ht ↦ chiSquaredPDFReal_of_neg ht), integral_zero]
    rcases lt_trichotomy x 0 with hx | rfl | hx
    · rw [show {ω | U ω ≤ x} = ∅ from Set.eq_empty_of_forall_notMem fun ω ↦ not_le.mpr
        (lt_of_lt_of_le hx (hU_nonneg ω)), measureReal_empty, setIntegral_congr_fun
        measurableSet_Iic (fun t ht ↦ chiSquaredPDFReal_of_neg (lt_of_le_of_lt ht hx)),
        integral_zero]
    · rw [hcdf_nonneg le_rfl, hF0, hIic0]
    · rw [hcdf_nonneg hx.le, ← Iic_union_Ioc_eq_Iic hx.le, setIntegral_union (Iic_disjoint_Ioc
        le_rfl) measurableSet_Ioc hint.integrableOn hint.integrableOn, hIic0, zero_add,
        ← intervalIntegral.integral_of_le hx.le]
      linarith [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hx.le
        (hF_cont.mono Icc_subset_Ici_self) (fun t ht ↦ hF_deriv t ht.1) hint.intervalIntegrable]
  have hlaw : HasLaw U (volume.withDensity (chiSquaredPDF k)) P :=
    ⟨hU, by rw [Measure.eq_of_cdf _ _ hcdf_eq, hchi_wd]⟩
  exact ⟨hasPDF_of_hasLaw_withDensity (measurable_chiSquaredPDF k).aemeasurable hlaw,
    pdf_eq_of_hasLaw_withDensity (measurable_chiSquaredPDF k).aemeasurable hlaw⟩

private theorem continuous_integral_pow_exp (m : ℕ) :
    Continuous (fun s : ℝ ↦ ∫ r in (0 : ℝ)..s, r ^ m * Real.exp (-(r ^ 2) / 2)) := by
  have hc : Continuous (fun r : ℝ ↦ r ^ m * Real.exp (-(r ^ 2) / 2)) := by fun_prop
  exact continuous_iff_continuousAt.mpr fun s ↦ (intervalIntegral.integral_hasDerivAt_right
    (hc.intervalIntegrable 0 s) (hc.stronglyMeasurableAtFilter volume (𝓝 s))
    hc.continuousAt).continuousAt

private theorem eq_pi_of_sin_eq_zero {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 (2 * Real.pi))
    (hs : Real.sin θ = 0) : θ = Real.pi := by
  obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.mp hs
  have hk0 : (0 : ℤ) < k := Int.cast_pos.mp
    (pos_of_mul_pos_left (by linarith [hθ.1] : (0 : ℝ) < k * Real.pi) Real.pi_pos.le)
  have hk2 : k < 2 := Int.cast_lt.mp (lt_of_mul_lt_mul_right
    (by linarith [hθ.2] : (k : ℝ) * Real.pi < (2 : ℝ) * Real.pi) Real.pi_pos.le)
  have hk1 : k = 1 := by omega
  subst hk1; simpa using hk.symm

/-! ## Case `n = 1` -/

/-- For a standard normal variable `X` and `0 ≤ u`, `P(X^2 ≤ u) = Φ(√u) - Φ(-√u)`. -/
theorem chiSquared_n1_cdf {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → ℝ}
    (hX : HasLaw X (gaussianReal 0 1) P) {u : ℝ} (hu : 0 ≤ u) :
    P.real {ω | X ω ^ 2 ≤ u} =
      cdf (gaussianReal 0 1) (Real.sqrt u) - cdf (gaussianReal 0 1) (-Real.sqrt u) := by
  have hset : {ω | X ω ^ 2 ≤ u} = {ω | X ω ∈ Set.Icc (-Real.sqrt u) (Real.sqrt u)} := by
    ext ω; simp only [Set.mem_ofPred_eq, Set.mem_Icc]
    exact ⟨fun h ↦ abs_le.mp (Real.abs_le_sqrt h),
      fun ⟨h1, h2⟩ ↦ (Real.sq_sqrt hu).symm ▸ sq_le_sq' h1 h2⟩
  rw [hset, hX.measureReal_eq (p := fun y ↦ y ∈ Set.Icc (-Real.sqrt u) (Real.sqrt u))
    measurableSet_Icc]
  change (gaussianReal 0 1).real (Set.Icc (-Real.sqrt u) (Real.sqrt u)) = _
  simpa using measureReal_gaussianReal_eq_cdf_zero_one 0 one_ne_zero
    (by linarith [Real.sqrt_nonneg u]) Set.Ioo_subset_Icc_self Set.Subset.rfl

/-- For `u < 0`, `P(X^2 ≤ u) = 0`. -/
theorem chiSquared_n1_cdf_of_neg {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → ℝ}
    {u : ℝ} (hu : u < 0) : P.real {ω | X ω ^ 2 ≤ u} = 0 := by
  rw [show {ω | X ω ^ 2 ≤ u} = ∅ from Set.eq_empty_of_forall_notMem fun ω ↦
    not_le.mpr (lt_of_lt_of_le hu (sq_nonneg _)), measureReal_empty]

/-- Derivative of `x ↦ Φ(√x) - Φ(-√x)` on `(0, ∞)` via the chain rule. -/
theorem chiSquared_n1_hasDerivAt_cdf {u : ℝ} (hu : 0 < u) :
    HasDerivAt
      (fun x ↦ cdf (gaussianReal 0 1) (Real.sqrt x) - cdf (gaussianReal 0 1) (-Real.sqrt x))
      (Real.exp (-u / 2) / Real.sqrt (2 * Real.pi * u)) u := by
  have hsqrt : HasDerivAt Real.sqrt (1 / (2 * Real.sqrt u)) u := Real.hasDerivAt_sqrt hu.ne'
  have hsub := ((hasDerivAt_cdf_gaussianReal 0 one_ne_zero (Real.sqrt u)).comp u hsqrt).sub
    ((hasDerivAt_cdf_gaussianReal 0 one_ne_zero (-Real.sqrt u)).comp u hsqrt.neg)
  have hval : gaussianPDFReal 0 1 (Real.sqrt u) * (1 / (2 * Real.sqrt u)) -
      gaussianPDFReal 0 1 (-Real.sqrt u) * -(1 / (2 * Real.sqrt u)) =
      Real.exp (-u / 2) / Real.sqrt (2 * Real.pi * u) := by
    have h1 : Real.sqrt (2 * Real.pi) ≠ 0 := by positivity
    have h2 : Real.sqrt u ≠ 0 := by positivity
    rw [gaussianPDFReal_zero_neg, gaussianPDFReal_zero_one, Real.sq_sqrt hu.le,
      Real.sqrt_mul (by positivity) u, show -(u / 2) = -u / 2 by ring]
    field_simp [h1, h2]; ring
  rwa [hval] at hsub

/-- Equivalence between `exp (-u / 2) / √(2 * π * u)` and `chiSquaredPDFReal 1 u` for `0 < u`. -/
theorem chiSquared_n1_formula_eq_chiSquaredPDFReal {u : ℝ} (hu : 0 < u) :
    Real.exp (-u / 2) / Real.sqrt (2 * Real.pi * u) =
      TauCeti.Probability.chiSquaredPDFReal 1 u := by
  have h2 : Real.sqrt 2 ≠ 0 := by positivity
  have hp : Real.sqrt Real.pi ≠ 0 := by positivity
  have hu' : Real.sqrt u ≠ 0 := by positivity
  rw [chiSquaredPDFReal_of_nonneg hu.le, show (1 : ℝ) / 2 - 1 = -(1 / 2) by ring,
    Real.rpow_neg hu.le, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow, Real.Gamma_one_half_eq,
    Real.sqrt_mul (by positivity) u, Real.sqrt_mul zero_le_two Real.pi]
  field_simp [h2, hp, hu']

/-- The square of a standard normal variable has the `χ²(1)` PDF. -/
theorem hasPDF_sq_gaussian {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → ℝ}
    (hX : HasLaw X (gaussianReal 0 1) P) :
    HasPDF (fun ω ↦ X ω ^ 2) P volume ∧
      pdf (fun ω ↦ X ω ^ 2) P volume =ᵐ[volume] TauCeti.Probability.chiSquaredPDF 1 := by
  have : IsProbabilityMeasure P := hX.isProbabilityMeasure
  have hcont : Continuous (cdf (gaussianReal 0 1)) := continuous_iff_continuousAt.mpr
    fun x ↦ (hasDerivAt_cdf_gaussianReal 0 one_ne_zero x).continuousAt
  exact hasPDF_chiSquared_of_cdf (hX.aemeasurable.pow_const 2) (fun _ ↦ sq_nonneg _) zero_lt_one
    (fun x ↦ cdf (gaussianReal 0 1) (Real.sqrt x) - cdf (gaussianReal 0 1) (-Real.sqrt x))
    (by simp) ((hcont.comp Real.continuous_sqrt).sub
      (hcont.comp Real.continuous_sqrt.neg)).continuousOn
    (fun u hu ↦ (chiSquared_n1_formula_eq_chiSquaredPDFReal hu) ▸ chiSquared_n1_hasDerivAt_cdf hu)
    (fun hu ↦ chiSquared_n1_cdf hX hu)

/-! ## Case `n = 2` via Polar Transformation -/

private theorem gaussian_prod_two_eq_withDensity :
    (gaussianReal 0 1).prod (gaussianReal 0 1) = volume.withDensity (fun p : ℝ × ℝ ↦
      ENNReal.ofReal ((1 / (2 * Real.pi)) * Real.exp (-(p.1 ^ 2 + p.2 ^ 2) / 2))) := by
  rw [gaussianReal_of_var_ne_zero 0 one_ne_zero, prod_withDensity (measurable_gaussianPDF 0 1)
    (measurable_gaussianPDF 0 1), ← Measure.volume_eq_prod ℝ ℝ]
  refine withDensity_congr_ae (ae_of_all _ fun p ↦ ?_)
  simp only [gaussianPDF, gaussianPDFReal_zero_one]
  rw [← ENNReal.ofReal_mul (by positivity)]; congr 1
  have hpi : (Real.sqrt (2 * Real.pi))⁻¹ * (Real.sqrt (2 * Real.pi))⁻¹ = 1 / (2 * Real.pi) := by
    rw [← mul_inv, Real.mul_self_sqrt (by positivity), one_div]
  calc _ = ((Real.sqrt (2 * Real.pi))⁻¹ * (Real.sqrt (2 * Real.pi))⁻¹) *
        (Real.exp (-(p.1 ^ 2 / 2)) * Real.exp (-(p.2 ^ 2 / 2))) := by ring
    _ = 1 / (2 * Real.pi) * Real.exp (-(p.1 ^ 2 + p.2 ^ 2) / 2) := by
      rw [hpi, ← Real.exp_add]; congr 2; ring

private theorem integrable_gaussian_prod_two :
    Integrable (fun p : ℝ × ℝ ↦
      (1 / (2 * Real.pi)) * Real.exp (-(p.1 ^ 2 + p.2 ^ 2) / 2)) volume :=
  integrable_of_eq_withDensity gaussian_prod_two_eq_withDensity
    (by fun_prop) (ae_of_all _ fun _ ↦ by positivity)

/-- Disk integral representation of `P(X^2 + Y^2 ≤ u)` for independent standard normals. -/
theorem chiSquared_n2_cdf_disk {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X Y : Ω → ℝ} (hXY : IndepFun X Y P) (hX : HasLaw X (gaussianReal 0 1) P)
    (hY : HasLaw Y (gaussianReal 0 1) P) {u : ℝ} :
    P.real {ω | X ω ^ 2 + Y ω ^ 2 ≤ u} =
      ∫ p in {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 ≤ u},
        (1 / (2 * Real.pi)) * Real.exp (-(p.1 ^ 2 + p.2 ^ 2) / 2) := by
  have : IsProbabilityMeasure P := hX.isProbabilityMeasure
  have hD : MeasurableSet {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 ≤ u} :=
    measurableSet_le ((measurable_fst.pow_const 2).add (measurable_snd.pow_const 2))
      measurable_const
  rw [(hXY.hasLaw_prod hX hY).measureReal_eq (p := fun p : ℝ × ℝ ↦ p.1 ^ 2 + p.2 ^ 2 ≤ u) hD,
    gaussian_prod_two_eq_withDensity, measureReal_withDensity_ofReal
      (ae_of_all _ fun _ ↦ by positivity) hD integrable_gaussian_prod_two.aemeasurable.restrict]

/-- Polar evaluation of the two-dimensional Gaussian disk integral via `integral_disk_polar`. -/
theorem chiSquared_n2_cdf_polar {u : ℝ} (hu : 0 ≤ u) :
    (∫ p in {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 ≤ u},
        (1 / (2 * Real.pi)) * Real.exp (-(p.1 ^ 2 + p.2 ^ 2) / 2)) =
      ∫ r in (0 : ℝ)..Real.sqrt u, r * Real.exp (-(r ^ 2) / 2) := by
  rw [show {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 ≤ u} =
      {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 ≤ (Real.sqrt u) ^ 2} by rw [Real.sq_sqrt hu],
    integral_disk_polar (Real.sqrt_nonneg u) integrable_gaussian_prod_two.integrableOn]
  have hinner : ∀ θ : ℝ, (∫ r in (0 : ℝ)..Real.sqrt u, r • ((1 / (2 * Real.pi)) *
      Real.exp (-((polarMap r θ).1 ^ 2 + (polarMap r θ).2 ^ 2) / 2))) =
      (1 / (2 * Real.pi)) * ∫ r in (0 : ℝ)..Real.sqrt u, r * Real.exp (-(r ^ 2) / 2) := fun θ ↦ by
    simp_rw [polarMap_circle, smul_eq_mul, show ∀ r : ℝ, r * (1 / (2 * Real.pi) *
      Real.exp (-(r ^ 2) / 2)) = (1 / (2 * Real.pi)) * (r * Real.exp (-(r ^ 2) / 2)) from
      fun r ↦ by ring, intervalIntegral.integral_const_mul]
  simp_rw [hinner, intervalIntegral.integral_const, smul_eq_mul, sub_zero]
  field_simp [Real.pi_ne_zero]

/-- Derivative of `x ↦ ∫ r in 0..√x, r * exp (-(r ^ 2) / 2)` on `(0, ∞)`. -/
theorem chiSquared_n2_hasDerivAt_cdf {u : ℝ} (hu : 0 < u) :
    HasDerivAt (fun x ↦ ∫ r in (0 : ℝ)..Real.sqrt x, r * Real.exp (-(r ^ 2) / 2))
      ((1 / 2) * Real.exp (-u / 2)) u := by
  let f : ℝ → ℝ := fun r ↦ r * Real.exp (-(r ^ 2) / 2)
  have hf_cont : Continuous f := by fun_prop
  have hcomp := (intervalIntegral.integral_hasDerivAt_right
    (hf_cont.intervalIntegrable 0 (Real.sqrt u))
    (hf_cont.stronglyMeasurableAtFilter volume (𝓝 (Real.sqrt u)))
    hf_cont.continuousAt).comp u (Real.hasDerivAt_sqrt hu.ne')
  have hs : Real.sqrt u ≠ 0 := by positivity
  have hval : f (Real.sqrt u) * (1 / (2 * Real.sqrt u)) = (1 / 2) * Real.exp (-u / 2) := by
    dsimp only [f]; rw [Real.sq_sqrt hu.le]; field_simp [hs]
  rwa [hval] at hcomp

/-- Equivalence between `(1 / 2) * exp (-u / 2)` and `chiSquaredPDFReal 2 u` for `0 < u`. -/
theorem chiSquared_n2_formula_eq_chiSquaredPDFReal {u : ℝ} (hu : 0 < u) :
    (1 / 2 : ℝ) * Real.exp (-u / 2) = TauCeti.Probability.chiSquaredPDFReal 2 u := by
  rw [chiSquaredPDFReal_of_nonneg hu.le]; norm_num [Real.Gamma_one]; ring

/-- The sum of squares of two independent standard normal variables has the `χ²(2)` PDF. -/
theorem hasPDF_sum_sq_two_gaussian {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X Y : Ω → ℝ} (hXY : IndepFun X Y P)
    (hX : HasLaw X (gaussianReal 0 1) P) (hY : HasLaw Y (gaussianReal 0 1) P) :
    HasPDF (fun ω ↦ X ω ^ 2 + Y ω ^ 2) P volume ∧
      pdf (fun ω ↦ X ω ^ 2 + Y ω ^ 2) P volume =ᵐ[volume]
        TauCeti.Probability.chiSquaredPDF 2 := by
  have : IsProbabilityMeasure P := hX.isProbabilityMeasure
  exact hasPDF_chiSquared_of_cdf
    ((hX.aemeasurable.pow_const 2).fun_add (hY.aemeasurable.pow_const 2))
    (fun _ ↦ add_nonneg (sq_nonneg _) (sq_nonneg _)) two_pos
    (fun x ↦ ∫ r in (0 : ℝ)..Real.sqrt x, r * Real.exp (-(r ^ 2) / 2)) (by simp)
    ((by simpa using continuous_integral_pow_exp 1 :
      Continuous fun s : ℝ ↦ ∫ r in (0 : ℝ)..s, r * Real.exp (-(r ^ 2) / 2)).comp
      Real.continuous_sqrt).continuousOn
    (fun u hu ↦ (chiSquared_n2_formula_eq_chiSquaredPDFReal hu) ▸ chiSquared_n2_hasDerivAt_cdf hu)
    (fun {u} hu ↦ by rw [chiSquared_n2_cdf_disk hXY hX hY, chiSquared_n2_cdf_polar hu])

/-! ## Case `n = 3` via Spherical Transformation -/

/-- Spherical coordinate transformation `T(ρ, φ, θ) = (ρ cos θ sin φ, ρ sin θ sin φ, ρ cos φ)`. -/
@[nolint defsWithUnderscore]
def sphericalMap (ρ φ θ : ℝ) : ℝ × ℝ × ℝ :=
  (ρ * Real.cos θ * Real.sin φ, ρ * Real.sin θ * Real.sin φ, ρ * Real.cos φ)

theorem sphericalMap_def : sphericalMap = fun ρ φ θ ↦
    (ρ * Real.cos θ * Real.sin φ, ρ * Real.sin θ * Real.sin φ, ρ * Real.cos φ) := by rfl

@[simp] theorem sphericalMap_apply (ρ φ θ : ℝ) : sphericalMap ρ φ θ =
    (ρ * Real.cos θ * Real.sin φ, ρ * Real.sin θ * Real.sin φ, ρ * Real.cos φ) := by rfl

/-- Squared Euclidean norm of `sphericalMap ρ φ θ` equals `ρ ^ 2`. -/
theorem sphericalMap_norm_sq (ρ φ θ : ℝ) :
    (sphericalMap ρ φ θ).1 ^ 2 + (sphericalMap ρ φ θ).2.1 ^ 2 +
      (sphericalMap ρ φ θ).2.2 ^ 2 = ρ ^ 2 := by
  simp only [sphericalMap_apply]
  rw [show (ρ * Real.cos θ * Real.sin φ) ^ 2 + (ρ * Real.sin θ * Real.sin φ) ^ 2 +
      (ρ * Real.cos φ) ^ 2 = ρ ^ 2 * ((Real.cos θ ^ 2 + Real.sin θ ^ 2) * Real.sin φ ^ 2 +
      Real.cos φ ^ 2) by ring, Real.cos_sq_add_sin_sq, one_mul, Real.sin_sq_add_cos_sq, mul_one]

/-- Explicit Fréchet derivative of `fun q : ℝ × ℝ × ℝ ↦ sphericalMap q.1 q.2.1 q.2.2`. -/
@[nolint defsWithUnderscore]
def sphericalFDeriv (ρ φ θ : ℝ) : ℝ × ℝ × ℝ →L[ℝ] ℝ × ℝ × ℝ :=
  { toFun := fun v ↦ (Real.cos θ * Real.sin φ * v.1 + ρ * Real.cos θ * Real.cos φ * v.2.1 -
        ρ * Real.sin θ * Real.sin φ * v.2.2, Real.sin θ * Real.sin φ * v.1 +
        ρ * Real.sin θ * Real.cos φ * v.2.1 + ρ * Real.cos θ * Real.sin φ * v.2.2,
      Real.cos φ * v.1 - ρ * Real.sin φ * v.2.1)
    map_add' := fun _ _ ↦ by ext <;> simp <;> ring
    map_smul' := fun _ _ ↦ by ext <;> simp <;> ring
    cont := by fun_prop }

theorem sphericalFDeriv_def : sphericalFDeriv = fun ρ φ θ ↦
    { toFun := fun v ↦ (Real.cos θ * Real.sin φ * v.1 + ρ * Real.cos θ * Real.cos φ * v.2.1 -
          ρ * Real.sin θ * Real.sin φ * v.2.2, Real.sin θ * Real.sin φ * v.1 +
          ρ * Real.sin θ * Real.cos φ * v.2.1 + ρ * Real.cos θ * Real.sin φ * v.2.2,
        Real.cos φ * v.1 - ρ * Real.sin φ * v.2.1)
      map_add' := fun _ _ ↦ by ext <;> simp <;> ring
      map_smul' := fun _ _ ↦ by ext <;> simp <;> ring
      cont := by fun_prop } := by rfl

@[simp] theorem sphericalFDeriv_apply (ρ φ θ : ℝ) (v : ℝ × ℝ × ℝ) : sphericalFDeriv ρ φ θ v =
    (Real.cos θ * Real.sin φ * v.1 + ρ * Real.cos θ * Real.cos φ * v.2.1 -
        ρ * Real.sin θ * Real.sin φ * v.2.2, Real.sin θ * Real.sin φ * v.1 +
        ρ * Real.sin θ * Real.cos φ * v.2.1 + ρ * Real.cos θ * Real.sin φ * v.2.2,
      Real.cos φ * v.1 - ρ * Real.sin φ * v.2.1) := by rfl

/-- Fréchet differentiability of the spherical coordinate transformation. -/
theorem hasFDerivAt_sphericalMap (q : ℝ × ℝ × ℝ) :
    HasFDerivAt (fun p : ℝ × ℝ × ℝ ↦ sphericalMap p.1 p.2.1 p.2.2)
      (sphericalFDeriv q.1 q.2.1 q.2.2) q := by
  let f1 := ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)
  let f2 := (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
  let f3 := (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
  have h1 : HasFDerivAt (fun p : ℝ × ℝ × ℝ ↦ p.1) f1 q := hasFDerivAt_fst
  have h2 : HasFDerivAt (fun p : ℝ × ℝ × ℝ ↦ p.2.1) f2 q := hasFDerivAt_fst.comp q hasFDerivAt_snd
  have h3 : HasFDerivAt (fun p : ℝ × ℝ × ℝ ↦ p.2.2) f3 q := hasFDerivAt_snd.comp q hasFDerivAt_snd
  rw [(show (fun p : ℝ × ℝ × ℝ ↦ sphericalMap p.1 p.2.1 p.2.2) = fun p ↦ (p.1 * Real.cos p.2.2 *
    Real.sin p.2.1, (p.1 * Real.sin p.2.2 * Real.sin p.2.1, p.1 * Real.cos p.2.1)) from
    funext fun p ↦ by simp [sphericalMap_apply])]
  convert ((h1.mul h3.cos).mul h2.sin).prodMk
    (((h1.mul h3.sin).mul h2.sin).prodMk (h1.mul h2.cos)) using 1
  exact ContinuousLinearMap.ext fun v ↦ by ext <;> simp [f1, f2, f3] <;> ring

/-- Jacobian determinant of the spherical coordinate transformation: `ρ ^ 2 * sin φ`. -/
theorem det_fderiv_sphericalMap (ρ φ θ : ℝ) :
    (fderiv ℝ (fun q : ℝ × ℝ × ℝ ↦ sphericalMap q.1 q.2.1 q.2.2) (ρ, φ, θ)).det =
      ρ ^ 2 * Real.sin φ := by
  rw [(hasFDerivAt_sphericalMap (ρ, φ, θ)).fderiv]
  let e : (ℝ × ℝ × ℝ) ≃ₗ[ℝ] (Fin 3 → ℝ) :=
    { toFun := fun q ↦ ![q.1, q.2.1, q.2.2], invFun := fun v ↦ (v 0, v 1, v 2)
      left_inv := fun _ ↦ by ext <;> rfl, right_inv := fun _ ↦ by ext i; fin_cases i <;> rfl
      map_add' := fun _ _ ↦ by ext i; fin_cases i <;> rfl
      map_smul' := fun _ _ ↦ by ext i; fin_cases i <;> rfl }
  let b := Module.Basis.ofEquivFun e
  have hentry : ∀ i j : Fin 3,
      LinearMap.toMatrix b b (sphericalFDeriv ρ φ θ : ℝ × ℝ × ℝ →ₗ[ℝ] ℝ × ℝ × ℝ) i j =
        e (sphericalFDeriv ρ φ θ (e.symm (Pi.single j 1))) i := fun i j ↦ by
    rw [LinearMap.toMatrix_apply, ContinuousLinearMap.coe_coe,
      Module.Basis.ofEquivFun_repr_apply, Module.Basis.coe_ofEquivFun]
  have hc0 : e.symm (Pi.single (0 : Fin 3) 1) = (1, 0, 0) := by simp [e]
  have hc1 : e.symm (Pi.single (1 : Fin 3) 1) = (0, 1, 0) := by simp [e]
  have hc2 : e.symm (Pi.single (2 : Fin 3) 1) = (0, 0, 1) := by simp [e]
  rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix b, Matrix.det_fin_three]
  simp_rw [hentry, hc0, hc1, hc2, sphericalFDeriv_apply, show ∀ p : ℝ × ℝ × ℝ, e p 0 = p.1 from
    fun _ ↦ rfl, show ∀ p : ℝ × ℝ × ℝ, e p 1 = p.2.1 from fun _ ↦ rfl,
    show ∀ p : ℝ × ℝ × ℝ, e p 2 = p.2.2 from fun _ ↦ rfl]
  calc _ = ρ ^ 2 * Real.sin φ *
      ((Real.cos θ ^ 2 + Real.sin θ ^ 2) * (Real.sin φ ^ 2 + Real.cos φ ^ 2)) := by ring
    _ = ρ ^ 2 * Real.sin φ := by
      rw [Real.cos_sq_add_sin_sq, Real.sin_sq_add_cos_sq, mul_one, mul_one]

/-- Injectivity of `sphericalMap` on `(0, ∞) × (0, π) × (0, 2π)`. -/
theorem sphericalMap_injOn :
    Set.InjOn (fun q : ℝ × ℝ × ℝ ↦ sphericalMap q.1 q.2.1 q.2.2)
      (Set.Ioi (0 : ℝ) ×ˢ (Set.Ioo 0 Real.pi ×ˢ Set.Ioo 0 (2 * Real.pi))) := by
  rintro ⟨ρ₁, φ₁, θ₁⟩ ⟨hρ₁, hφ₁, hθ₁⟩ ⟨ρ₂, φ₂, θ₂⟩ ⟨hρ₂, hφ₂, hθ₂⟩ heq
  dsimp only at hρ₁ hφ₁ hθ₁ hρ₂ hφ₂ hθ₂ heq; rw [Set.mem_Ioi] at hρ₁ hρ₂
  have hρ : ρ₁ = ρ₂ := by
    have := congrArg (fun p : ℝ × ℝ × ℝ ↦ p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2) heq
    simp only [sphericalMap_norm_sq] at this; nlinarith [mul_self_nonneg (ρ₁ - ρ₂)]
  subst hρ
  have hφ : φ₁ = φ₂ := Real.strictAntiOn_cos.injOn ⟨hφ₁.1.le, hφ₁.2.le⟩
    ⟨hφ₂.1.le, hφ₂.2.le⟩ (mul_left_cancel₀ hρ₁.ne' (by
      simpa [sphericalMap_apply] using congrArg (fun p : ℝ × ℝ × ℝ ↦ p.2.2) heq))
  subst hφ
  have hcoef : ρ₁ * Real.sin φ₁ ≠ 0 :=
    (mul_pos hρ₁ (Real.sin_pos_of_pos_of_lt_pi hφ₁.1 hφ₁.2)).ne'
  have hcosθ : Real.cos θ₁ = Real.cos θ₂ := mul_left_cancel₀ hcoef (by
    have h1 := congrArg Prod.fst heq; simp only [sphericalMap_apply] at h1; linarith)
  have hsinθ : Real.sin θ₁ = Real.sin θ₂ := mul_left_cancel₀ hcoef (by
    have h2 := congrArg (fun p : ℝ × ℝ × ℝ ↦ p.2.1) heq
    simp only [sphericalMap_apply] at h2; linarith)
  refine Prod.ext rfl (Prod.ext rfl ?_)
  by_cases hs : 0 ≤ Real.sin θ₁
  · have hle : ∀ {θ}, θ ∈ Set.Ioo 0 (2 * Real.pi) → 0 ≤ Real.sin θ → θ ≤ Real.pi :=
      fun {θ} hθ _ ↦ by
        by_contra hlt; have hp := Real.sin_pos_of_pos_of_lt_pi (by linarith : 0 < θ - Real.pi)
          (by linarith [hθ.2]); rw [Real.sin_sub_pi] at hp; linarith
    exact Real.strictAntiOn_cos.injOn ⟨hθ₁.1.le, hle hθ₁ hs⟩
      ⟨hθ₂.1.le, hle hθ₂ (hsinθ ▸ hs)⟩ hcosθ
  · have hgt : ∀ {θ}, θ ∈ Set.Ioo 0 (2 * Real.pi) → Real.sin θ < 0 → Real.pi < θ :=
      fun {θ} hθ h ↦ by
        by_contra hle; exact absurd (Real.sin_nonneg_of_nonneg_of_le_pi hθ.1.le
          (not_lt.mp hle)) (not_le.mpr h)
    have hπ₁ := hgt hθ₁ (not_le.mp hs); have hπ₂ := hgt hθ₂ (hsinθ ▸ not_le.mp hs)
    have hceq : Real.cos (2 * Real.pi - θ₁) = Real.cos (2 * Real.pi - θ₂) := by
      rw [Real.cos_two_pi_sub, Real.cos_two_pi_sub, hcosθ]
    linarith [Real.strictAntiOn_cos.injOn (x₁ := 2 * Real.pi - θ₁) (x₂ := 2 * Real.pi - θ₂)
      ⟨by linarith [hθ₁.2], by linarith⟩ ⟨by linarith [hθ₂.2], by linarith⟩ hceq]

private theorem exists_spherical_azimuth {x y : ℝ} (hcut : ¬(y = 0 ∧ 0 ≤ x)) :
    let r := Real.sqrt (x ^ 2 + y ^ 2)
    0 < r ∧ ∃ θ ∈ Set.Ioo 0 (2 * Real.pi), Real.cos θ = x / r ∧ Real.sin θ = y / r := by
  have hxy_pos : 0 < x ^ 2 + y ^ 2 := by_contra fun hle ↦
    have h0 : x ^ 2 + y ^ 2 = 0 :=
      le_antisymm (not_lt.mp hle) (add_nonneg (sq_nonneg x) (sq_nonneg y))
    hcut ⟨by nlinarith [sq_nonneg x, sq_nonneg y], by nlinarith [sq_nonneg x, sq_nonneg y]⟩
  let r := Real.sqrt (x ^ 2 + y ^ 2)
  have hr_pos : 0 < r := Real.sqrt_pos.mpr hxy_pos
  have hr_sq : r ^ 2 = x ^ 2 + y ^ 2 := Real.sq_sqrt hxy_pos.le
  have hxr_bnd : -1 ≤ x / r ∧ x / r ≤ 1 := abs_le.mp (by
    rw [abs_div, abs_of_pos hr_pos, div_le_one hr_pos, ← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (by linarith [sq_nonneg y]))
  refine ⟨hr_pos, ?_⟩
  by_cases hy0 : 0 ≤ y
  · have hxr_lt : x / r < 1 := by
      rcases hy0.eq_or_lt with hy_eq | hy_pos
      · have hx_neg : x < 0 := by by_contra h; exact hcut ⟨hy_eq.symm, not_lt.mp h⟩
        rw [show r = -x by dsimp only [r]; rw [← hy_eq]; simp [Real.sqrt_sq_eq_abs,
          abs_of_neg hx_neg], div_neg, div_self hx_neg.ne]; norm_num
      · exact (div_lt_one hr_pos).mpr ((le_abs_self x).trans_lt (by
          rw [← Real.sqrt_sq_eq_abs]
          exact Real.sqrt_lt_sqrt (sq_nonneg x) (by linarith [sq_pos_of_pos hy_pos])))
    refine ⟨Real.arccos (x / r), ⟨Real.arccos_pos.mpr hxr_lt,
      lt_of_le_of_lt (Real.arccos_le_pi _) (by linarith [Real.pi_pos])⟩,
      Real.cos_arccos hxr_bnd.1 hxr_bnd.2, ?_⟩
    rw [Real.sin_arccos, show 1 - (x / r) ^ 2 = (y / r) ^ 2 by
      field_simp [hr_pos.ne']; linarith [hr_sq], Real.sqrt_sq (div_nonneg hy0 hr_pos.le)]
  · have hxr_strict : -1 < x / r ∧ x / r < 1 := abs_lt.mp (by
      rw [abs_div, abs_of_pos hr_pos, div_lt_one hr_pos, ← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_lt_sqrt (sq_nonneg x) (by linarith [sq_pos_of_neg (not_le.mp hy0)]))
    refine ⟨2 * Real.pi - Real.arccos (x / r), ⟨by linarith [Real.arccos_lt_pi.mpr hxr_strict.1,
      Real.pi_pos], by linarith [Real.arccos_pos.mpr hxr_strict.2]⟩,
      by rw [Real.cos_two_pi_sub, Real.cos_arccos hxr_bnd.1 hxr_bnd.2], ?_⟩
    rw [Real.sin_two_pi_sub, Real.sin_arccos, show 1 - (x / r) ^ 2 = (-y / r) ^ 2 by
        field_simp [hr_pos.ne']; linarith [hr_sq],
      Real.sqrt_sq (div_nonneg (by linarith) hr_pos.le)]
    ring

/-- Exact image of the spherical box `(0, a] × (0, π) × (0, 2π)`: the closed ball of radius `a`
minus the half-plane `{p | p.2.1 = 0 ∧ 0 ≤ p.1}`. -/
theorem sphericalMap_image_ball {a : ℝ} (ha : 0 ≤ a) :
    (fun q : ℝ × ℝ × ℝ ↦ sphericalMap q.1 q.2.1 q.2.2) ''
        (Set.Ioc (0 : ℝ) a ×ˢ (Set.Ioo 0 Real.pi ×ˢ Set.Ioo 0 (2 * Real.pi))) =
      {p : ℝ × ℝ × ℝ | p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2 ≤ a ^ 2} \
        {p : ℝ × ℝ × ℝ | p.2.1 = 0 ∧ 0 ≤ p.1} := by
  ext ⟨x, y, z⟩; constructor
  · rintro ⟨⟨ρ, φ, θ⟩, ⟨⟨hρ0, hρa⟩, hφ, hθ⟩, hp⟩
    dsimp only at hρ0 hρa hφ hθ hp; rw [← hp]
    refine ⟨by simp only [Set.mem_ofPred_eq, sphericalMap_norm_sq]
               exact sq_le_sq' (by linarith) hρa, ?_⟩
    rintro ⟨hy0, hx0⟩; simp only [sphericalMap_apply] at hy0 hx0
    have hsinφ : 0 < Real.sin φ := Real.sin_pos_of_pos_of_lt_pi hφ.1 hφ.2
    have hsinθ : Real.sin θ = 0 :=
      (mul_eq_zero.mp ((mul_eq_zero.mp hy0).resolve_right hsinφ.ne')).resolve_left hρ0.ne'
    rw [eq_pi_of_sin_eq_zero hθ hsinθ, Real.cos_pi] at hx0; nlinarith [mul_pos hρ0 hsinφ]
  · rintro ⟨hball, hcut⟩; simp only [Set.mem_ofPred_eq] at hball hcut
    obtain ⟨hr_pos, θ, hθ_mem, hcosθ, hsinθ⟩ := exists_spherical_azimuth hcut
    let r := Real.sqrt (x ^ 2 + y ^ 2); have hr_ne : r ≠ 0 := hr_pos.ne'
    have hr_sq : r ^ 2 = x ^ 2 + y ^ 2 := Real.sq_sqrt (by positivity)
    let ρ := Real.sqrt (x ^ 2 + y ^ 2 + z ^ 2)
    have hρ_pos : 0 < ρ :=
      Real.sqrt_pos.mpr (by linarith [sq_pos_of_pos hr_pos, hr_sq, sq_nonneg z])
    have hρ_sq : ρ ^ 2 = x ^ 2 + y ^ 2 + z ^ 2 := Real.sq_sqrt (by positivity)
    have hz_bnd : -1 < z / ρ ∧ z / ρ < 1 := abs_lt.mp (by
      rw [abs_div, abs_of_pos hρ_pos, div_lt_one hρ_pos, ← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_lt_sqrt (sq_nonneg z) (by linarith [sq_pos_of_pos hr_pos, hr_sq]))
    let φ := Real.arccos (z / ρ)
    have hcosφ : Real.cos φ = z / ρ := Real.cos_arccos hz_bnd.1.le hz_bnd.2.le
    have hsinφ : Real.sin φ = r / ρ := by
      rw [Real.sin_arccos, show 1 - (z / ρ) ^ 2 = (r / ρ) ^ 2 by
        field_simp [hρ_pos.ne']; linarith [hρ_sq, hr_sq],
        Real.sqrt_sq (div_nonneg hr_pos.le hρ_pos.le)]
    change Real.cos θ = x / r at hcosθ; change Real.sin θ = y / r at hsinθ
    refine ⟨(ρ, φ, θ), ⟨⟨hρ_pos, Real.sqrt_le_iff.mpr ⟨ha, by linarith [hball]⟩⟩,
      ⟨Real.arccos_pos.mpr hz_bnd.2, Real.arccos_lt_pi.mpr hz_bnd.1⟩, hθ_mem⟩, ?_⟩
    dsimp only; simp only [sphericalMap_apply, hcosφ, hsinφ, hcosθ, hsinθ]
    refine Prod.ext (by field_simp [hρ_pos.ne', hr_ne])
      (Prod.ext (by field_simp [hρ_pos.ne', hr_ne]) (by field_simp [hρ_pos.ne']))

private theorem volume_spherical_branchCut_zero :
    volume {p : ℝ × ℝ × ℝ | p.2.1 = 0 ∧ 0 ≤ p.1} = 0 := by
  let L : (ℝ × ℝ × ℝ) →ₗ[ℝ] ℝ := (LinearMap.fst ℝ ℝ ℝ).comp (LinearMap.snd ℝ ℝ (ℝ × ℝ))
  have hker : LinearMap.ker L ≠ ⊤ := fun h ↦ by
    have hmem : (0, (1 : ℝ), (0 : ℝ)) ∈ LinearMap.ker L := h.symm ▸ Submodule.mem_top
    simp [L] at hmem
  have := Measure.prod.instIsAddHaarMeasure (volume : Measure ℝ) (volume : Measure (ℝ × ℝ))
  exact le_antisymm ((measure_mono (show {p : ℝ × ℝ × ℝ | p.2.1 = 0 ∧ 0 ≤ p.1} ⊆
    LinearMap.ker L from fun _ hp ↦ hp.1)).trans
    (Measure.addHaar_submodule volume _ hker).le) zero_le

/-- Ball integral in spherical coordinates via `changeOfVariables_spatial`. -/
theorem integral_ball_spherical {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a : ℝ} (ha : 0 ≤ a) {g : ℝ × ℝ × ℝ → E}
    (hg : IntegrableOn g {p : ℝ × ℝ × ℝ | p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2 ≤ a ^ 2}) :
    ∫ p in {p : ℝ × ℝ × ℝ | p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2 ≤ a ^ 2}, g p =
      ∫ θ in (0 : ℝ)..2 * Real.pi, ∫ φ in (0 : ℝ)..Real.pi, ∫ ρ in (0 : ℝ)..a,
        (ρ ^ 2 * Real.sin φ) • g (sphericalMap ρ φ θ) := by
  let S : Set (ℝ × ℝ × ℝ) := Set.Ioc (0 : ℝ) a ×ˢ (Set.Ioo 0 Real.pi ×ˢ Set.Ioo 0 (2 * Real.pi))
  let T : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := fun q ↦ sphericalMap q.1 q.2.1 q.2.2
  have hS_meas : MeasurableSet S :=
    measurableSet_Ioc.prod (measurableSet_Ioo.prod measurableSet_Ioo)
  have hT_inj : Set.InjOn T S :=
    sphericalMap_injOn.mono (Set.prod_mono Set.Ioc_subset_Ioi_self Set.Subset.rfl)
  have hT_deriv : ∀ q ∈ S, HasFDerivWithinAt T (fderiv ℝ T q) S q := fun q _ ↦ by
    rw [(hasFDerivAt_sphericalMap q).fderiv]; exact (hasFDerivAt_sphericalMap q).hasFDerivWithinAt
  have hB_ae : T '' S =ᵐ[volume] {p : ℝ × ℝ × ℝ | p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2 ≤ a ^ 2} := by
    rw [sphericalMap_image_ball ha]; exact sdiff_null_ae_eq_self volume_spherical_branchCut_zero
  rw [← setIntegral_congr_set hB_ae, changeOfVariables_spatial hS_meas hT_deriv hT_inj g]
  have hcongr : Set.EqOn (fun q ↦ |(fderiv ℝ T q).det| • g (T q))
      (fun q ↦ (q.1 ^ 2 * Real.sin q.2.1) • g (T q)) S := fun q hq ↦ by
    dsimp only; rw [det_fderiv_sphericalMap, abs_of_nonneg (mul_nonneg (sq_nonneg _)
      (Real.sin_pos_of_pos_of_lt_pi hq.2.1.1 hq.2.1.2).le)]
  rw [setIntegral_congr_fun hS_meas hcongr]
  have h_abs_int : IntegrableOn (fun q ↦ |(fderiv ℝ T q).det| • g (T q)) S := by
    have := Measure.prod.instIsAddHaarMeasure (volume : Measure ℝ) (volume : Measure (ℝ × ℝ))
    exact (integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume hS_meas hT_deriv
      hT_inj g).mp (hg.mono_set (by rw [sphericalMap_image_ball ha]; exact Set.sdiff_subset))
  let F : ℝ → ℝ → ℝ → E := fun ρ φ θ ↦ (ρ ^ 2 * Real.sin φ) • g (sphericalMap ρ φ θ)
  have hF_int : Integrable (fun q : ℝ × (ℝ × ℝ) ↦ F q.1 q.2.1 q.2.2) ((volume.restrict
      (Set.Ioc 0 a)).prod (volume.restrict (Set.Ioo 0 Real.pi ×ˢ Set.Ioo 0 (2 * Real.pi)))) := by
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod]; exact h_abs_int.congr_fun hcongr hS_meas
  rw [show ∫ q in S, (q.1 ^ 2 * Real.sin q.2.1) • g (T q) =
      ∫ r in Set.Ioo 0 Real.pi ×ˢ Set.Ioo 0 (2 * Real.pi), ∫ ρ in Set.Ioc 0 a, F ρ r.1 r.2 from by
    rw [show S = Set.Ioc 0 a ×ˢ (Set.Ioo 0 Real.pi ×ˢ Set.Ioo 0 (2 * Real.pi)) from rfl,
      Measure.volume_eq_prod ℝ (ℝ × ℝ), ← Measure.prod_restrict]
    exact integral_prod_symm (fun q : ℝ × ℝ × ℝ ↦ F q.1 q.2.1 q.2.2) hF_int,
    show (∫ r in Set.Ioo 0 Real.pi ×ˢ Set.Ioo 0 (2 * Real.pi), ∫ ρ in Set.Ioc 0 a, F ρ r.1 r.2) =
      ∫ θ in Set.Ioo 0 (2 * Real.pi),
        ∫ φ in Set.Ioo 0 Real.pi, ∫ ρ in Set.Ioc 0 a, F ρ φ θ from by
    rw [Measure.volume_eq_prod ℝ ℝ, ← Measure.prod_restrict]
    exact integral_prod_symm (fun r : ℝ × ℝ ↦ ∫ ρ in Set.Ioc 0 a, F ρ r.1 r.2)
      (by rw [Measure.prod_restrict, ← Measure.volume_eq_prod]; exact hF_int.integral_prod_right)]
  have h_rho : ∀ φ θ, ∫ ρ in Set.Ioc 0 a, F ρ φ θ = ∫ ρ in (0 : ℝ)..a, F ρ φ θ :=
    fun φ θ ↦ (intervalIntegral.integral_of_le ha).symm
  have h_phi : ∀ θ, (∫ φ in Set.Ioo 0 Real.pi, ∫ ρ in (0 : ℝ)..a, F ρ φ θ) =
      ∫ φ in (0 : ℝ)..Real.pi, ∫ ρ in (0 : ℝ)..a, F ρ φ θ := fun θ ↦ by
    rw [setIntegral_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le Real.pi_pos.le]
  simp_rw [h_rho, h_phi]
  rw [setIntegral_congr_set Ioo_ae_eq_Ioc,
    ← intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]

private theorem gaussian_prod_three_eq_withDensity :
    (gaussianReal 0 1).prod ((gaussianReal 0 1).prod (gaussianReal 0 1)) =
      volume.withDensity (fun p : ℝ × ℝ × ℝ ↦ ENNReal.ofReal ((1 / (2 * Real.pi) ^ (3 / 2 : ℝ)) *
        Real.exp (-(p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2) / 2))) := by
  rw [gaussian_prod_two_eq_withDensity, gaussianReal_of_var_ne_zero 0 one_ne_zero,
    prod_withDensity (measurable_gaussianPDF 0 1) (by fun_prop),
    ← Measure.volume_eq_prod ℝ (ℝ × ℝ)]
  refine withDensity_congr_ae (ae_of_all _ fun p ↦ ?_)
  simp only [gaussianPDF, gaussianPDFReal_zero_one]
  rw [← ENNReal.ofReal_mul (by positivity)]; congr 1
  have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
  have hs : (2 * Real.pi) ^ (1 / 2 : ℝ) ≠ 0 := by positivity
  have hsqrt : (Real.sqrt (2 * Real.pi))⁻¹ * (1 / (2 * Real.pi)) =
      1 / (2 * Real.pi) ^ (3 / 2 : ℝ) := by
    rw [Real.sqrt_eq_rpow, show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num, Real.rpow_add h2pi,
      Real.rpow_one]; field_simp [hs, h2pi.ne']
  calc _ = ((Real.sqrt (2 * Real.pi))⁻¹ * (1 / (2 * Real.pi))) *
        (Real.exp (-(p.1 ^ 2 / 2)) * Real.exp (-(p.2.1 ^ 2 + p.2.2 ^ 2) / 2)) := by ring
    _ = 1 / (2 * Real.pi) ^ (3 / 2 : ℝ) *
        Real.exp (-(p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2) / 2) := by
      rw [hsqrt, ← Real.exp_add]; congr 2; ring

private theorem integrable_gaussian_prod_three :
    Integrable (fun p : ℝ × ℝ × ℝ ↦ (1 / (2 * Real.pi) ^ (3 / 2 : ℝ)) *
      Real.exp (-(p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2) / 2)) volume :=
  integrable_of_eq_withDensity gaussian_prod_three_eq_withDensity
    (by fun_prop) (ae_of_all _ fun _ ↦ by positivity)

/-- Ball integral representation of `P(X^2 + Y^2 + Z^2 ≤ u)` for independent normals. -/
theorem chiSquared_n3_cdf_ball {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X Y Z : Ω → ℝ} (hXYZ : iIndepFun ![X, Y, Z] P) (hX : HasLaw X (gaussianReal 0 1) P)
    (hY : HasLaw Y (gaussianReal 0 1) P) (hZ : HasLaw Z (gaussianReal 0 1) P) {u : ℝ} :
    P.real {ω | X ω ^ 2 + Y ω ^ 2 + Z ω ^ 2 ≤ u} =
      ∫ p in {p : ℝ × ℝ × ℝ | p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2 ≤ u},
        (1 / (2 * Real.pi) ^ (3 / 2 : ℝ)) *
          Real.exp (-(p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2) / 2) := by
  have : IsProbabilityMeasure P := hX.isProbabilityMeasure
  have hYZ : HasLaw (fun ω ↦ (Y ω, Z ω)) ((gaussianReal 0 1).prod (gaussianReal 0 1)) P :=
    (by simpa using hXYZ.indepFun (show (1 : Fin 3) ≠ 2 by decide) : IndepFun Y Z P).hasLaw_prod
      hY hZ
  have hmeas : ∀ i : Fin 3, AEMeasurable (![X, Y, Z] i) P := fun i ↦ by
    fin_cases i <;> [exact hX.aemeasurable; exact hY.aemeasurable; exact hZ.aemeasurable]
  have hB : MeasurableSet {p : ℝ × ℝ × ℝ | p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2 ≤ u} :=
    measurableSet_le (((measurable_fst.pow_const 2).add ((measurable_fst.comp
      measurable_snd).pow_const 2)).add ((measurable_snd.comp measurable_snd).pow_const 2))
      measurable_const
  rw [((hXYZ.indepFun_prodMk₀ hmeas 1 2 0 (by decide) (by decide)).symm.hasLaw_prod hX
    hYZ).measureReal_eq (p := fun p : ℝ × ℝ × ℝ ↦ p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2 ≤ u) hB,
    gaussian_prod_three_eq_withDensity, measureReal_withDensity_ofReal
      (ae_of_all _ fun _ ↦ by positivity) hB integrable_gaussian_prod_three.aemeasurable.restrict]

/-- Spherical evaluation of the three-dimensional Gaussian ball integral. -/
theorem chiSquared_n3_cdf_spherical {u : ℝ} (hu : 0 ≤ u) :
    (∫ p in {p : ℝ × ℝ × ℝ | p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2 ≤ u},
        (1 / (2 * Real.pi) ^ (3 / 2 : ℝ)) *
          Real.exp (-(p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2) / 2)) =
      (2 / Real.sqrt (2 * Real.pi)) *
        ∫ ρ in (0 : ℝ)..Real.sqrt u, ρ ^ 2 * Real.exp (-(ρ ^ 2) / 2) := by
  rw [show {p : ℝ × ℝ × ℝ | p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2 ≤ u} =
      {p : ℝ × ℝ × ℝ | p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2 ≤ (Real.sqrt u) ^ 2}
      by rw [Real.sq_sqrt hu],
    integral_ball_spherical (Real.sqrt_nonneg u) integrable_gaussian_prod_three.integrableOn]
  have h_rho : ∀ φ θ : ℝ, (∫ ρ in (0 : ℝ)..Real.sqrt u, (ρ ^ 2 * Real.sin φ) •
      ((1 / (2 * Real.pi) ^ (3 / 2 : ℝ)) * Real.exp (-((sphericalMap ρ φ θ).1 ^ 2 +
        (sphericalMap ρ φ θ).2.1 ^ 2 + (sphericalMap ρ φ θ).2.2 ^ 2) / 2))) =
      Real.sin φ * ((1 / (2 * Real.pi) ^ (3 / 2 : ℝ)) *
        ∫ ρ in (0 : ℝ)..Real.sqrt u, ρ ^ 2 * Real.exp (-(ρ ^ 2) / 2)) := fun φ θ ↦ by
    simp_rw [sphericalMap_norm_sq, smul_eq_mul, show ∀ ρ : ℝ, ρ ^ 2 * Real.sin φ *
      ((1 / (2 * Real.pi) ^ (3 / 2 : ℝ)) * Real.exp (-(ρ ^ 2) / 2)) =
      (Real.sin φ * (1 / (2 * Real.pi) ^ (3 / 2 : ℝ))) * (ρ ^ 2 * Real.exp (-(ρ ^ 2) / 2)) from
      fun ρ ↦ by ring, intervalIntegral.integral_const_mul]; ring
  simp_rw [h_rho, intervalIntegral.integral_mul_const, integral_sin, Real.cos_zero,
    Real.cos_pi, show (1 : ℝ) - -1 = 2 by ring, intervalIntegral.integral_const, smul_eq_mul,
    sub_zero]
  have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
  have hs : Real.sqrt (2 * Real.pi) ≠ 0 := by positivity
  rw [(show (2 * Real.pi) ^ (3 / 2 : ℝ) = (2 * Real.pi) * Real.sqrt (2 * Real.pi) by
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add h2pi, Real.rpow_one,
      ← Real.sqrt_eq_rpow])]
  field_simp [hs, h2pi.ne']

/-- Derivative of `(2 / √(2π)) * ∫ ρ in 0..√x, ρ ^ 2 * exp (-(ρ ^ 2) / 2)` on `(0, ∞)`. -/
theorem chiSquared_n3_hasDerivAt_cdf {u : ℝ} (hu : 0 < u) :
    HasDerivAt (fun x ↦ (2 / Real.sqrt (2 * Real.pi)) *
        ∫ ρ in (0 : ℝ)..Real.sqrt x, ρ ^ 2 * Real.exp (-(ρ ^ 2) / 2))
      (Real.sqrt u * Real.exp (-u / 2) / Real.sqrt (2 * Real.pi)) u := by
  let f : ℝ → ℝ := fun ρ ↦ ρ ^ 2 * Real.exp (-(ρ ^ 2) / 2)
  have hf_cont : Continuous f := by fun_prop
  have hcomp := ((intervalIntegral.integral_hasDerivAt_right
    (hf_cont.intervalIntegrable 0 (Real.sqrt u))
    (hf_cont.stronglyMeasurableAtFilter volume (𝓝 (Real.sqrt u)))
    hf_cont.continuousAt).comp u (Real.hasDerivAt_sqrt hu.ne')).const_mul
    (2 / Real.sqrt (2 * Real.pi))
  have hs : Real.sqrt u ≠ 0 := by positivity
  have hp : Real.sqrt (2 * Real.pi) ≠ 0 := by positivity
  have hdiv : u / Real.sqrt u = Real.sqrt u := by rw [div_eq_iff hs, Real.mul_self_sqrt hu.le]
  have hval : 2 / Real.sqrt (2 * Real.pi) * (f (Real.sqrt u) * (1 / (2 * Real.sqrt u))) =
      Real.sqrt u * Real.exp (-u / 2) / Real.sqrt (2 * Real.pi) := by
    dsimp only [f]; rw [Real.sq_sqrt hu.le]
    rw [show 2 / Real.sqrt (2 * Real.pi) * (u * Real.exp (-u / 2) * (1 / (2 * Real.sqrt u))) =
      (u / Real.sqrt u) * Real.exp (-u / 2) / Real.sqrt (2 * Real.pi)
      by field_simp [hs, hp], hdiv]
  rw [hval] at hcomp; simpa only [Function.comp_def, f] using hcomp

/-- Equivalence between `√u * exp (-u / 2) / √(2π)` and `chiSquaredPDFReal 3 u` for `0 < u`. -/
theorem chiSquared_n3_formula_eq_chiSquaredPDFReal {u : ℝ} (hu : 0 < u) :
    Real.sqrt u * Real.exp (-u / 2) / Real.sqrt (2 * Real.pi) =
      TauCeti.Probability.chiSquaredPDFReal 3 u := by
  have h2 : Real.sqrt 2 ≠ 0 := by positivity
  have hp : Real.sqrt Real.pi ≠ 0 := by positivity
  rw [chiSquaredPDFReal_of_nonneg hu.le, show (3 : ℝ) / 2 - 1 = 1 / 2 by norm_num,
    ← Real.sqrt_eq_rpow, show (2 : ℝ) ^ ((3 : ℝ) / 2) = 2 * Real.sqrt 2 by
      rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add two_pos, Real.rpow_one,
        ← Real.sqrt_eq_rpow],
    show Real.Gamma ((3 : ℝ) / 2) = (1 / 2) * Real.sqrt Real.pi by
      rw [show (3 : ℝ) / 2 = 1 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num),
        Real.Gamma_one_half_eq], Real.sqrt_mul zero_le_two Real.pi]
  field_simp [h2, hp]

/-- The sum of squares of three independent standard normals has the `χ²(3)` PDF. -/
theorem hasPDF_sum_sq_three_gaussian {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X Y Z : Ω → ℝ} (hXYZ : iIndepFun ![X, Y, Z] P) (hX : HasLaw X (gaussianReal 0 1) P)
    (hY : HasLaw Y (gaussianReal 0 1) P) (hZ : HasLaw Z (gaussianReal 0 1) P) :
    HasPDF (fun ω ↦ X ω ^ 2 + Y ω ^ 2 + Z ω ^ 2) P volume ∧
      pdf (fun ω ↦ X ω ^ 2 + Y ω ^ 2 + Z ω ^ 2) P volume =ᵐ[volume]
        TauCeti.Probability.chiSquaredPDF 3 := by
  have : IsProbabilityMeasure P := hX.isProbabilityMeasure
  exact hasPDF_chiSquared_of_cdf (((hX.aemeasurable.pow_const 2).fun_add
    (hY.aemeasurable.pow_const 2)).fun_add (hZ.aemeasurable.pow_const 2))
    (fun _ ↦ add_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) (sq_nonneg _)) (by norm_num)
    (fun x ↦ (2 / Real.sqrt (2 * Real.pi)) *
      ∫ ρ in (0 : ℝ)..Real.sqrt x, ρ ^ 2 * Real.exp (-(ρ ^ 2) / 2)) (by simp)
    (continuous_const.mul
      ((continuous_integral_pow_exp 2).comp Real.continuous_sqrt)).continuousOn
    (fun u hu ↦ (chiSquared_n3_formula_eq_chiSquaredPDFReal hu) ▸ chiSquared_n3_hasDerivAt_cdf hu)
    (fun {u} hu ↦ by rw [chiSquared_n3_cdf_ball hXYZ hX hY hZ, chiSquared_n3_cdf_spherical hu])

/-! ## General `n` via Gamma Substitution and Table 1 -/

/-- Gamma integral under scaling substitution `t = r * s` (`r > 0`). -/
theorem gamma_scaled_integral {α r : ℝ} (hα : 0 < α) (hr : 0 < r) :
    ∫ s in Set.Ioi (0 : ℝ), r ^ α * s ^ (α - 1) * Real.exp (-(r * s)) = Real.Gamma α := by
  have hcongr : Set.EqOn (fun s ↦ r ^ α * s ^ (α - 1) * Real.exp (-(r * s)))
      (fun s ↦ r * (Real.exp (-(r * s)) * (r * s) ^ (α - 1))) (Set.Ioi 0) := fun s hs ↦ by
    have hrpow : r * r ^ (α - 1) = r ^ α := by
      have h := Real.rpow_add hr 1 (α - 1); rw [Real.rpow_one] at h; rw [← h]; norm_num
    dsimp only; rw [Real.mul_rpow hr.le (le_of_lt hs), ← hrpow]; ring
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_const_mul,
    MeasureTheory.integral_comp_mul_left_Ioi (fun t ↦ Real.exp (-t) * t ^ (α - 1)) 0 hr,
    mul_zero, ← Real.Gamma_eq_integral hα, smul_eq_mul, mul_inv_cancel_left₀ hr.ne']

/-- The Gamma density integrates to `1` over `(0, ∞)`. -/
theorem integral_gammaPDFReal_eq_one {α r : ℝ} (hα : 0 < α) (hr : 0 < r) :
    ∫ x in Set.Ioi (0 : ℝ), ProbabilityTheory.gammaPDFReal α r x = 1 := by
  rw [setIntegral_congr_fun measurableSet_Ioi (fun _ hx ↦ by
      rw [gammaPDFReal, ite_eq_left hx.le]; ring :
      Set.EqOn (ProbabilityTheory.gammaPDFReal α r)
        (fun x ↦ (Real.Gamma α)⁻¹ * (r ^ α * x ^ (α - 1) * Real.exp (-(r * x)))) (Set.Ioi 0)),
    integral_const_mul, gamma_scaled_integral hα hr,
    inv_mul_cancel₀ (Real.Gamma_pos_of_pos hα).ne']

/-- Identification of `chiSquaredPDFReal n x` with `gammaPDFReal (n / 2) (1 / 2) x`. -/
theorem chiSquaredPDFReal_eq_gammaPDFReal_half (n x : ℝ) :
    TauCeti.Probability.chiSquaredPDFReal n x =
      ProbabilityTheory.gammaPDFReal (n / 2) (1 / 2) x :=
  chiSquaredPDFReal_eq_gammaPDFReal n x

/-- The sum of squares of `n ≥ 1` independent standard normal variables has the `χ²(n)` PDF. -/
theorem hasPDF_sum_sq_gaussian {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] [Nonempty ι]
    {P : Measure Ω} {X : ι → Ω → ℝ} (hindep : iIndepFun X P)
    (hlaw : ∀ i, HasLaw (X i) (gaussianReal 0 1) P) :
    HasPDF (fun ω ↦ ∑ i, X i ω ^ 2) P volume ∧
      pdf (fun ω ↦ ∑ i, X i ω ^ 2) P volume =ᵐ[volume]
        TauCeti.Probability.chiSquaredPDF (Fintype.card ι) :=
  let hlaw_chi := iIndepFun.hasLaw_sum_sq_gaussian hindep hlaw
  let hcard : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  ⟨hasPDF_of_hasLaw_chiSquaredMeasure hcard hlaw_chi,
    pdf_eq_chiSquaredPDF_of_hasLaw_chiSquaredMeasure hcard hlaw_chi⟩

/-- Table 1 (`n = 1`): `chiSquaredPDFReal 1 x = exp (-x / 2) / √(2 * π * x)` for `0 < x`. -/
theorem chiSquaredPDFReal_one {x : ℝ} (hx : 0 < x) :
    TauCeti.Probability.chiSquaredPDFReal 1 x = Real.exp (-x / 2) / Real.sqrt (2 * Real.pi * x) :=
  (chiSquared_n1_formula_eq_chiSquaredPDFReal hx).symm

/-- Table 1 (`n = 2`): `chiSquaredPDFReal 2 x = exp (-x / 2) / 2` for `0 < x`. -/
theorem chiSquaredPDFReal_two {x : ℝ} (hx : 0 < x) :
    TauCeti.Probability.chiSquaredPDFReal 2 x = Real.exp (-x / 2) / 2 := by
  rw [← chiSquared_n2_formula_eq_chiSquaredPDFReal hx]; ring

/-- Table 1 (`n = 3`): `chiSquaredPDFReal 3 x = √x * exp (-x / 2) / √(2 * π)` for `0 < x`. -/
theorem chiSquaredPDFReal_three {x : ℝ} (hx : 0 < x) :
    TauCeti.Probability.chiSquaredPDFReal 3 x =
      Real.sqrt x * Real.exp (-x / 2) / Real.sqrt (2 * Real.pi) :=
  (chiSquared_n3_formula_eq_chiSquaredPDFReal hx).symm

/-- Table 1 (`n = 4`): `chiSquaredPDFReal 4 x = x * exp (-x / 2) / 4` for `0 < x`. -/
theorem chiSquaredPDFReal_four {x : ℝ} (hx : 0 < x) :
    TauCeti.Probability.chiSquaredPDFReal 4 x = x * Real.exp (-x / 2) / 4 := by
  rw [chiSquaredPDFReal_of_nonneg hx.le]; norm_num [Real.Gamma_one]

/-- Table 1 (`n = 5`): simplified formula for `chiSquaredPDFReal 5 x` when `0 < x`. -/
theorem chiSquaredPDFReal_five {x : ℝ} (hx : 0 < x) :
    TauCeti.Probability.chiSquaredPDFReal 5 x =
      x ^ (3 / 2 : ℝ) * Real.exp (-x / 2) / (3 * Real.sqrt (2 * Real.pi)) := by
  have h2 : Real.sqrt 2 ≠ 0 := by positivity
  have hp : Real.sqrt Real.pi ≠ 0 := by positivity
  rw [chiSquaredPDFReal_of_nonneg hx.le, show (5 : ℝ) / 2 - 1 = 3 / 2 by norm_num,
    Real.sqrt_mul zero_le_two Real.pi,
    show Real.Gamma ((5 : ℝ) / 2) = (3 / 4 : ℝ) * Real.sqrt Real.pi by
      rw [show (5 : ℝ) / 2 = 3 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num),
        show (3 : ℝ) / 2 = 1 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num),
        Real.Gamma_one_half_eq]; ring,
    show (2 : ℝ) ^ ((5 : ℝ) / 2) = 4 * Real.sqrt 2 by
      rw [show (5 : ℝ) / 2 = 2 + 1 / 2 by norm_num, Real.rpow_add two_pos, ← Real.sqrt_eq_rpow]
      norm_num]
  field_simp [h2, hp]

/-- Table 1 (`n = 6`): `chiSquaredPDFReal 6 x = x ^ 2 * exp (-x / 2) / 16` for `0 < x`. -/
theorem chiSquaredPDFReal_six {x : ℝ} (hx : 0 < x) :
    TauCeti.Probability.chiSquaredPDFReal 6 x = x ^ 2 * Real.exp (-x / 2) / 16 := by
  rw [chiSquaredPDFReal_of_nonneg hx.le, show (6 : ℝ) / 2 - 1 = (2 : ℕ) by norm_num,
    Real.rpow_natCast, show Real.Gamma ((6 : ℝ) / 2) = 2 by
      rw [show (6 : ℝ) / 2 = (2 : ℕ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]; norm_num]
  norm_num

end

end Papers.arxiv_2609_30529

end
