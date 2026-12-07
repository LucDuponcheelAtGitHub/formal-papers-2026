module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Olivier Guéant, "Convex Order Beyond
   Dimension One: Projection Tests, Counterexamples and Gaussian Mixtures", arXiv:2610.07404,
   https://arxiv.org/abs/2610.07404. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2610_07404.SphereUniform

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Probability.Distributions.Beta.Basic

/-!
# Perturbation Polynomial Density and Radial Order Reductions

This module formalizes the polynomial radial density, dimension-reduction factorization, and
radial order reduction results of Section 2.3 of Olivier Guéant,
*Convex Order Beyond Dimension One: Projection Tests, Counterexamples and Gaussian Mixtures*
(`arXiv:2610.07404`), building on `Papers.«arxiv-2610.07404».SphereUniform`:

1. **Perturbation polynomials $Q$ and $P$**: `perturbationPolyQ` and `perturbationPolyP`,
   expanded form $P(s) = \frac{3}{14} s^2 - \frac{17}{14} s^4 + 2 s^6 - s^8$, boundary values
   $P(0) = P(1) = 0$, and derivative formulas.
2. **Radial probability density (Lemma 4)**: bound
   $|P'(s)| \le 13/14$ on $[0, 1]$, positivity on $(0, 1)$, and induced probability measure
   `radialPolynomialRadiusMeasure` with density $f_S(s) = (1 - P'(s))\mathbf{1}_{(0,1)}(s)$.
3. **Dimension-reduction lemma for $|V_d|$ (Lemma 5)**:
   multiplicative factorization $|V_d| \stackrel{\mathcal{D}}{=} B_d |V_2|$ for $d > 2$ with
   $B_d \ge 0$ independent of $V_2$ and $B_d^2 \sim \mathrm{Beta}(1, (d-2)/2)$, and preservation
   of increasing convex order $R|V_2| \lesssim_{\mathrm{icx}} S|V_2| \implies
   R|V_d| \lesssim_{\mathrm{icx}} S|V_d|$.
4. **Radial order reductions (Propositions 3 and 4)**:
   $R U_d \lesssim_{\mathrm{cx}} S U_d' \implies R \lesssim_{\mathrm{icx}} S$ for $d \ge 1$ and
   $R|V_d| \lesssim_{\mathrm{icx}} S|V_d| \implies R U_d \lesssim_{\mathrm{1d-proj-cx}} S U_d'$
   for $d \ge 2$.

## Main declarations

* `Papers.«arxiv-2610.07404».perturbationPolyQ`, `Papers.«arxiv-2610.07404».perturbationPolyP`:
  polynomials $Q(s) = (s^2 - 1/2)^2 - 1/28$ and $P(s) = s^2(1 - s^2)Q(s)$.
* `Papers.«arxiv-2610.07404».radialPolynomialDensity`,
  `Papers.«arxiv-2610.07404».radialPolynomialRadiusMeasure`,
  `Papers.«arxiv-2610.07404».radial_polynomial_density`: density $(1 - P'(s))\mathbf{1}_{(0,1)}(s)$
  and probability measure on $(0, 1)$ (Lemma 4).
* `Papers.«arxiv-2610.07404».radial_angular_factor_law`,
  `Papers.«arxiv-2610.07404».radial_angular_factor_reduction`: dimension reduction
  $|V_d| \stackrel{\mathcal{D}}{=} B_d |V_2|$ and $R|V_2| \lesssim_{\mathrm{icx}} S|V_2| \implies
  R|V_d| \lesssim_{\mathrm{icx}} S|V_d|$ for $d > 2$ (Lemma 5).
* `Papers.«arxiv-2610.07404».increasingConvexOrderRV_of_convexOrderRV_smul_sphere`,
  `projectedConvexOrderRV_smul_sphere_of_increasingConvexOrderRV_abs_firstCoord`:
  necessity for convex order and sufficiency for 1-dimensional projected convex order of radial
  spherical mixtures.
* `ae_prod_fst`, `ae_prod_snd`: product-measure almost-everywhere pullback helpers.

## Source correspondence

* Section 2.3.3, definitions of $Q$ and $P$: `perturbationPolyQ`, `perturbationPolyP`,
  `perturbationPolyP_eq_expanded`.
* Section 2.3.3, Lemma 4: `abs_deriv_perturbationPolyP_le`, `radialPolynomialDensity`,
  `radialPolynomialRadiusMeasure`, `isProbabilityMeasure_radialPolynomialRadiusMeasure`,
  `radial_polynomial_density`.
* Section 2.3.3, Lemma 5: `radial_angular_factor_law`, `radial_angular_factor_reduction`.
* Section 2.3.1, Propositions 3 and 4:
  `increasingConvexOrderRV_of_convexOrderRV_smul_sphere`,
  `projectedConvexOrderRV_smul_sphere_of_increasingConvexOrderRV_abs_firstCoord`.

## Formalization notes

None.
-/

public section

noncomputable section

open MeasureTheory Filter Set ProbabilityTheory
open scoped NNReal ENNReal Topology RealInnerProductSpace BigOperators

namespace Papers.arxiv_2610_07404

/-! ### 1. Perturbation polynomials `Q` and `P` -/

section PerturbationPolynomials

/-- Auxiliary polynomial $Q(s) = (s^2 - 1/2)^2 - 1/28$ defining the radial perturbation. -/
def perturbationPolyQ (s : ℝ) : ℝ :=
  (s ^ 2 - 1 / 2) ^ 2 - 1 / 28

/-- Definitional unfolding of `perturbationPolyQ`. -/
lemma perturbationPolyQ_def (s : ℝ) :
    perturbationPolyQ s = (s ^ 2 - 1 / 2) ^ 2 - 1 / 28 := by
  rfl

@[simp, grind =]
lemma perturbationPolyQ_apply (s : ℝ) :
    perturbationPolyQ s = (s ^ 2 - 1 / 2) ^ 2 - 1 / 28 := by
  rfl

/-- Perturbation polynomial $P(s) = s^2 (1 - s^2) Q(s)$ on $[0, 1]$. -/
def perturbationPolyP (s : ℝ) : ℝ :=
  s ^ 2 * (1 - s ^ 2) * perturbationPolyQ s

/-- Definitional unfolding of `perturbationPolyP`. -/
lemma perturbationPolyP_def (s : ℝ) :
    perturbationPolyP s = s ^ 2 * (1 - s ^ 2) * perturbationPolyQ s := by
  rfl

@[simp, grind =]
lemma perturbationPolyP_apply (s : ℝ) :
    perturbationPolyP s = s ^ 2 * (1 - s ^ 2) * perturbationPolyQ s := by
  rfl

/-- Expanded polynomial representation
$P(s) = \frac{3}{14} s^2 - \frac{17}{14} s^4 + 2 s^6 - s^8$. -/
theorem perturbationPolyP_eq_expanded (s : ℝ) :
    perturbationPolyP s = 3 / 14 * s ^ 2 - 17 / 14 * s ^ 4 + 2 * s ^ 6 - s ^ 8 := by
  rw [perturbationPolyP_def, perturbationPolyQ_def]
  ring

/-- Boundary value $P(0) = 0$. -/
theorem perturbationPolyP_zero : perturbationPolyP 0 = 0 := by
  rw [perturbationPolyP_def]
  norm_num

/-- Boundary value $P(1) = 0$. -/
theorem perturbationPolyP_one : perturbationPolyP 1 = 0 := by
  rw [perturbationPolyP_def]
  norm_num

/-- Factored derivative of `perturbationPolyP`:
$P'(s) = 2s(1 - 2s^2)Q(s) + 4s^3(1 - s^2)(s^2 - 1/2)$. -/
theorem hasDerivAt_perturbationPolyP (s : ℝ) :
    HasDerivAt perturbationPolyP
      (2 * s * (1 - 2 * s ^ 2) * perturbationPolyQ s +
        4 * s ^ 3 * (1 - s ^ 2) * (s ^ 2 - 1 / 2)) s := by
  have heq : perturbationPolyP =
      fun x : ℝ ↦ 3 / 14 * x ^ 2 - 17 / 14 * x ^ 4 + 2 * x ^ 6 - x ^ 8 :=
    funext perturbationPolyP_eq_expanded
  rw [heq]
  have hd2 := (hasDerivAt_pow 2 s).const_mul (3 / 14)
  have hd4 := (hasDerivAt_pow 4 s).const_mul (17 / 14)
  have hd6 := (hasDerivAt_pow 6 s).const_mul 2
  have hd8 := hasDerivAt_pow 8 s
  convert ((hd2.sub hd4).add hd6).sub hd8 using 1
  rw [perturbationPolyQ_def]
  norm_num
  ring

/-- `deriv perturbationPolyP` in factored form. -/
theorem deriv_perturbationPolyP (s : ℝ) :
    deriv perturbationPolyP s =
      2 * s * (1 - 2 * s ^ 2) * perturbationPolyQ s +
        4 * s ^ 3 * (1 - s ^ 2) * (s ^ 2 - 1 / 2) :=
  (hasDerivAt_perturbationPolyP s).deriv

/-- `deriv perturbationPolyP` in expanded polynomial form. -/
theorem deriv_perturbationPolyP_eq_expanded (s : ℝ) :
    deriv perturbationPolyP s = 3 / 7 * s - 34 / 7 * s ^ 3 + 12 * s ^ 5 - 8 * s ^ 7 := by
  rw [deriv_perturbationPolyP, perturbationPolyQ_def]
  ring

/-- Continuity of `perturbationPolyP` on `ℝ`. -/
theorem continuous_perturbationPolyP : Continuous perturbationPolyP := by
  have heq : perturbationPolyP =
      fun x : ℝ ↦ 3 / 14 * x ^ 2 - 17 / 14 * x ^ 4 + 2 * x ^ 6 - x ^ 8 :=
    funext perturbationPolyP_eq_expanded
  rw [heq]; fun_prop

/-- Continuity of `deriv perturbationPolyP` on `ℝ`. -/
theorem continuous_deriv_perturbationPolyP : Continuous (deriv perturbationPolyP) := by
  have heq : deriv perturbationPolyP =
      fun s : ℝ ↦ 3 / 7 * s - 34 / 7 * s ^ 3 + 12 * s ^ 5 - 8 * s ^ 7 :=
    funext deriv_perturbationPolyP_eq_expanded
  rw [heq]; fun_prop

end PerturbationPolynomials

/-! ### 2. Probability density and radius measures (Lemma 4) -/

section PolynomialDensity

/-- Lebesgue density $f_S(s) = (1 - P'(s))\mathbf{1}_{(0,1)}(s)$ of the perturbed radius $S$. -/
def radialPolynomialDensity (s : ℝ) : ℝ :=
  if 0 < s ∧ s < 1 then 1 - deriv perturbationPolyP s else 0

/-- Definitional unfolding of `radialPolynomialDensity`. -/
lemma radialPolynomialDensity_def (s : ℝ) :
    radialPolynomialDensity s =
      if 0 < s ∧ s < 1 then 1 - deriv perturbationPolyP s else 0 := by
  rfl

@[simp, grind =]
lemma radialPolynomialDensity_apply (s : ℝ) :
    radialPolynomialDensity s =
      if 0 < s ∧ s < 1 then 1 - deriv perturbationPolyP s else 0 := by
  rfl

/-- **Lemma 4, derivative bound**:
$|P'(s)| \le 13/14$ for all $s \in [0, 1]$. -/
theorem abs_deriv_perturbationPolyP_le {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    |deriv perturbationPolyP s| ≤ 13 / 14 := by
  rcases hs with ⟨hs0, hs1⟩
  have hsq_nn : 0 ≤ s ^ 2 := sq_nonneg s
  have hsq_le : s ^ 2 ≤ 1 := by nlinarith
  have hhalf_abs : |s ^ 2 - 1 / 2| ≤ 1 / 2 := abs_le.mpr ⟨by linarith, by linarith⟩
  have hhalf_sq_le : (s ^ 2 - 1 / 2) ^ 2 ≤ 1 / 4 := by nlinarith [sq_nonneg (s ^ 2 - 1 / 2)]
  have hQ_abs : |perturbationPolyQ s| ≤ 3 / 14 := by
    rw [perturbationPolyQ_def, abs_le]
    exact ⟨by linarith [sq_nonneg (s ^ 2 - 1 / 2)], by linarith⟩
  have h1m2_abs : |1 - 2 * s ^ 2| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
  have hterm1 : |2 * s * (1 - 2 * s ^ 2) * perturbationPolyQ s| ≤ 3 / 7 := by
    rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), abs_of_nonneg hs0]
    have h12 : 2 * s * |1 - 2 * s ^ 2| ≤ 2 := by nlinarith [abs_nonneg (1 - 2 * s ^ 2)]
    nlinarith [abs_nonneg (perturbationPolyQ s)]
  have hprod_le : s ^ 2 * (1 - s ^ 2) ≤ 1 / 4 := by
    have hid : s ^ 2 * (1 - s ^ 2) = 1 / 4 - (s ^ 2 - 1 / 2) ^ 2 := by ring
    linarith [sq_nonneg (s ^ 2 - 1 / 2)]
  have hprod_nn : 0 ≤ s ^ 2 * (1 - s ^ 2) := mul_nonneg hsq_nn (by linarith)
  have hs3_le : s ^ 3 * (1 - s ^ 2) ≤ 1 / 4 := by
    have heq : s ^ 3 * (1 - s ^ 2) = s * (s ^ 2 * (1 - s ^ 2)) := by ring
    rw [heq]; nlinarith
  have hs3_nn : 0 ≤ s ^ 3 * (1 - s ^ 2) := mul_nonneg (pow_nonneg hs0 3) (by linarith)
  have hterm2 : |4 * s ^ 3 * (1 - s ^ 2) * (s ^ 2 - 1 / 2)| ≤ 1 / 2 := by
    have heq : 4 * s ^ 3 * (1 - s ^ 2) * (s ^ 2 - 1 / 2) =
        (4 * (s ^ 3 * (1 - s ^ 2))) * (s ^ 2 - 1 / 2) := by ring
    rw [heq, abs_mul, abs_of_nonneg (by linarith)]
    nlinarith [abs_nonneg (s ^ 2 - 1 / 2)]
  rw [deriv_perturbationPolyP]
  calc |2 * s * (1 - 2 * s ^ 2) * perturbationPolyQ s +
          4 * s ^ 3 * (1 - s ^ 2) * (s ^ 2 - 1 / 2)|
      ≤ |2 * s * (1 - 2 * s ^ 2) * perturbationPolyQ s| +
          |4 * s ^ 3 * (1 - s ^ 2) * (s ^ 2 - 1 / 2)| := abs_add_le _ _
    _ ≤ 3 / 7 + 1 / 2 := add_le_add hterm1 hterm2
    _ = 13 / 14 := by norm_num

/-- On `(0, 1)`, `radialPolynomialDensity s ≥ 1 / 14`. -/
theorem radialPolynomialDensity_ge_of_mem_Ioo {s : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) 1) :
    1 / 14 ≤ radialPolynomialDensity s := by
  rw [radialPolynomialDensity_def, ite_eq_left_iff.mpr fun h ↦ False.elim (h ⟨hs.1, hs.2⟩)]
  have habs := abs_deriv_perturbationPolyP_le ⟨hs.1.le, hs.2.le⟩
  linarith [(abs_le.mp habs).2]

/-- On `(0, 1)`, `radialPolynomialDensity s > 0`. -/
theorem radialPolynomialDensity_pos_of_mem_Ioo {s : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) 1) :
    0 < radialPolynomialDensity s :=
  lt_of_lt_of_le (by norm_num) (radialPolynomialDensity_ge_of_mem_Ioo hs)

/-- `radialPolynomialDensity` is nonnegative everywhere on `ℝ`. -/
theorem radialPolynomialDensity_nonneg (s : ℝ) : 0 ≤ radialPolynomialDensity s := by
  by_cases hs : s ∈ Set.Ioo (0 : ℝ) 1
  · exact (radialPolynomialDensity_pos_of_mem_Ioo hs).le
  · rw [radialPolynomialDensity_def, ite_eq_right_iff.mpr fun h ↦ False.elim (hs ⟨h.1, h.2⟩)]

/-- `radialPolynomialDensity` is Borel measurable. -/
theorem measurable_radialPolynomialDensity : Measurable radialPolynomialDensity := by
  have heq : radialPolynomialDensity =
      (Set.Ioo (0 : ℝ) 1).indicator (fun s ↦ 1 - deriv perturbationPolyP s) := by
    ext s; simp [Set.indicator]
  rw [heq]
  exact (continuous_const.sub continuous_deriv_perturbationPolyP).measurable.indicator
    measurableSet_Ioo

/-- `radialPolynomialDensity` is Lebesgue integrable on `ℝ`. -/
theorem integrable_radialPolynomialDensity : Integrable radialPolynomialDensity volume := by
  have hbound : ∀ s : ℝ, ‖radialPolynomialDensity s‖ ≤
      (Set.Ioc (0 : ℝ) 1).indicator (fun _ ↦ (2 : ℝ)) s := by
    intro s
    rw [Real.norm_of_nonneg (radialPolynomialDensity_nonneg s), radialPolynomialDensity_def]
    split_ifs with hs
    · rw [Set.indicator_of_mem (Set.mem_Ioc.mpr ⟨hs.1, hs.2.le⟩)]
      have habs := abs_deriv_perturbationPolyP_le ⟨hs.1.le, hs.2.le⟩
      linarith [(abs_le.mp habs).1]
    · exact Set.indicator_nonneg (fun _ _ ↦ by norm_num) s
  exact (integrableOn_const (hs := measure_Ioc_lt_top.ne)).integrable_indicator
    measurableSet_Ioc |>.mono' measurable_radialPolynomialDensity.aestronglyMeasurable
    (ae_of_all _ hbound)

/-- Canonical probability measure on `ℝ` with density
$f_S(s) = (1 - P'(s))\mathbf{1}_{(0,1)}(s)$. -/
def radialPolynomialRadiusMeasure : Measure ℝ :=
  volume.withDensity fun s ↦ ENNReal.ofReal (radialPolynomialDensity s)

/-- Definitional unfolding of `radialPolynomialRadiusMeasure`. -/
lemma radialPolynomialRadiusMeasure_def :
    radialPolynomialRadiusMeasure =
      volume.withDensity fun s ↦ ENNReal.ofReal (radialPolynomialDensity s) := by
  rfl

private lemma ae_eq_Ioc_radialPolynomialDensity (f : ℝ → ℝ) :
    (fun s ↦ radialPolynomialDensity s * f s) =ᵐ[volume]
      (Set.Ioc (0 : ℝ) 1).indicator (fun s ↦ (1 - deriv perturbationPolyP s) * f s) := by
  rw [Filter.EventuallyEq, ae_iff]
  refine measure_mono_null (fun x hx ↦ ?_) (measure_singleton (1 : ℝ))
  by_cases hx1 : x = 1
  · exact hx1
  · exfalso; apply hx
    by_cases hx0 : 0 < x
    · by_cases hxl : x < 1
      · simp [hx0, hxl, hxl.le]
      · have hnot : ¬ x ≤ 1 := fun hle ↦ hx1 (le_antisymm hle (not_lt.mp hxl))
        simp [hxl, hnot]
    · simp [hx0]

/-- Integration against `radialPolynomialRadiusMeasure` reduces to an interval integral on `[0, 1]`
against `1 - deriv perturbationPolyP`. -/
theorem integral_radialPolynomialRadiusMeasure_eq (f : ℝ → ℝ) :
    (∫ s : ℝ, f s ∂radialPolynomialRadiusMeasure) =
      ∫ s in (0 : ℝ)..1, (1 - deriv perturbationPolyP s) * f s := by
  rw [radialPolynomialRadiusMeasure_def,
    show (fun s ↦ ENNReal.ofReal (radialPolynomialDensity s)) =
      fun s ↦ ((radialPolynomialDensity s).toNNReal : ℝ≥0∞) from rfl,
    integral_withDensity_eq_integral_smul measurable_radialPolynomialDensity.real_toNNReal]
  simp_rw [NNReal.smul_def, smul_eq_mul, Real.coe_toNNReal _ (radialPolynomialDensity_nonneg _)]
  rw [integral_congr_ae (ae_eq_Ioc_radialPolynomialDensity f),
    integral_indicator measurableSet_Ioc, intervalIntegral.integral_of_le zero_le_one]

/-- The Lebesgue integral of `radialPolynomialDensity` over `ℝ` equals `1`. -/
theorem integral_radialPolynomialDensity_eq_one :
    ∫ s : ℝ, radialPolynomialDensity s = 1 := by
  have h1 : (∫ s : ℝ, (1 : ℝ) ∂radialPolynomialRadiusMeasure) =
      ∫ s : ℝ, radialPolynomialDensity s := by
    rw [radialPolynomialRadiusMeasure_def,
      show (fun s ↦ ENNReal.ofReal (radialPolynomialDensity s)) =
        fun s ↦ ((radialPolynomialDensity s).toNNReal : ℝ≥0∞) from rfl,
      integral_withDensity_eq_integral_smul measurable_radialPolynomialDensity.real_toNNReal]
    simp only [NNReal.smul_def, smul_eq_mul, mul_one,
      Real.coe_toNNReal _ (radialPolynomialDensity_nonneg _)]
  rw [← h1, integral_radialPolynomialRadiusMeasure_eq]
  simp_rw [mul_one]
  have hderiv : ∀ s ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun x : ℝ ↦ x - perturbationPolyP x) (1 - deriv perturbationPolyP s) s := by
    intro s _
    rw [deriv_perturbationPolyP]
    exact (hasDerivAt_id s).sub (hasDerivAt_perturbationPolyP s)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((continuous_const.sub continuous_deriv_perturbationPolyP).intervalIntegrable 0 1)]
  simp

/-- `radialPolynomialRadiusMeasure` is a probability measure. -/
theorem isProbabilityMeasure_radialPolynomialRadiusMeasure :
    IsProbabilityMeasure radialPolynomialRadiusMeasure := by
  refine ⟨?_⟩
  rw [radialPolynomialRadiusMeasure_def, withDensity_apply _ MeasurableSet.univ,
    setLIntegral_univ,
    ← ofReal_integral_eq_lintegral_ofReal integrable_radialPolynomialDensity
      (ae_of_all _ radialPolynomialDensity_nonneg),
    integral_radialPolynomialDensity_eq_one, ENNReal.ofReal_one]

/-- Almost every sample from `radialPolynomialRadiusMeasure` lies in `(0, 1)`. -/
theorem ae_mem_Ioo_radialPolynomialRadiusMeasure :
    ∀ᵐ s ∂radialPolynomialRadiusMeasure, s ∈ Set.Ioo (0 : ℝ) 1 := by
  rw [ae_iff]
  change radialPolynomialRadiusMeasure (Set.Ioo (0 : ℝ) 1)ᶜ = 0
  rw [radialPolynomialRadiusMeasure_def, withDensity_apply _ measurableSet_Ioo.compl]
  have hzero : ∀ s ∈ (Set.Ioo (0 : ℝ) 1)ᶜ, ENNReal.ofReal (radialPolynomialDensity s) = 0 := by
    intro s hs
    rw [radialPolynomialDensity_def, ite_eq_right_iff.mpr fun h ↦ False.elim (hs ⟨h.1, h.2⟩),
      ENNReal.ofReal_zero]
  rw [setLIntegral_congr_fun measurableSet_Ioo.compl hzero]
  simp

/-- **Lemma 4**: $|P'(s)| \le 13/14$ on $[0, 1]$, and
$s \mapsto (1 - P'(s))\mathbf{1}_{(0,1)}(s)$ is a probability density positive on $(0, 1)$. -/
theorem radial_polynomial_density :
    (∀ s ∈ Set.Icc (0 : ℝ) 1, |deriv perturbationPolyP s| ≤ 13 / 14) ∧
      (∀ s ∈ Set.Ioo (0 : ℝ) 1, 0 < radialPolynomialDensity s) ∧
      IsProbabilityMeasure radialPolynomialRadiusMeasure :=
  ⟨fun _ hs ↦ abs_deriv_perturbationPolyP_le hs,
    fun _ hs ↦ radialPolynomialDensity_pos_of_mem_Ioo hs,
    isProbabilityMeasure_radialPolynomialRadiusMeasure⟩

/-- Canonical uniform probability measure on `(0, 1)` (modeling $R \sim \mathrm{Unif}[0, 1]$). -/
def uniformUnitIntervalMeasure : Measure ℝ :=
  volume.restrict (Set.Ioo (0 : ℝ) 1)

/-- Definitional unfolding of `uniformUnitIntervalMeasure`. -/
lemma uniformUnitIntervalMeasure_def :
    uniformUnitIntervalMeasure = volume.restrict (Set.Ioo (0 : ℝ) 1) := by
  rfl

/-- `uniformUnitIntervalMeasure` is a probability measure. -/
theorem isProbabilityMeasure_uniformUnitIntervalMeasure :
    IsProbabilityMeasure uniformUnitIntervalMeasure := by
  refine ⟨?_⟩
  rw [uniformUnitIntervalMeasure_def, Measure.restrict_apply_univ, Real.volume_Ioo]
  norm_num

/-- Almost every sample from `uniformUnitIntervalMeasure` lies in `(0, 1)`. -/
theorem ae_mem_Ioo_uniformUnitIntervalMeasure :
    ∀ᵐ r ∂uniformUnitIntervalMeasure, r ∈ Set.Ioo (0 : ℝ) 1 := by
  rw [ae_iff]
  change uniformUnitIntervalMeasure (Set.Ioo (0 : ℝ) 1)ᶜ = 0
  rw [uniformUnitIntervalMeasure_def, Measure.restrict_apply measurableSet_Ioo.compl]
  simp

/-- Integration against `uniformUnitIntervalMeasure` equals the interval integral on `[0, 1]`. -/
theorem integral_uniformUnitIntervalMeasure_eq (f : ℝ → ℝ) :
    (∫ r : ℝ, f r ∂uniformUnitIntervalMeasure) = ∫ r in (0 : ℝ)..1, f r := by
  rw [uniformUnitIntervalMeasure_def, ← integral_indicator measurableSet_Ioo]
  have hae : (Set.Ioo (0 : ℝ) 1).indicator f =ᵐ[volume] (Set.Ioc (0 : ℝ) 1).indicator f := by
    rw [Filter.EventuallyEq, ae_iff]
    refine measure_mono_null (fun x hx ↦ ?_) (measure_singleton (1 : ℝ))
    by_cases hx1 : x = 1
    · exact hx1
    · exfalso; apply hx
      by_cases hx0 : 0 < x
      · by_cases hxl : x < 1
        · simp [hx0, hxl, hxl.le]
        · have hnot : ¬ x ≤ 1 := fun hle ↦ hx1 (le_antisymm hle (not_lt.mp hxl))
          simp [hxl, hnot]
      · simp [hx0]
  rw [integral_congr_ae hae, integral_indicator measurableSet_Ioc,
    intervalIntegral.integral_of_le zero_le_one]

end PolynomialDensity

/-! ### 3. Almost-everywhere product and atomless-law measurability helpers -/

section MeasureHelpers

/-- Pullback of an a.e. property along the first projection of a product measure. -/
theorem ae_prod_fst {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} {p : α → Prop} (h : ∀ᵐ x ∂μ, p x) :
    ∀ᵐ q ∂(μ.prod ν), p q.1 :=
  Measure.quasiMeasurePreserving_fst.ae h

/-- Pullback of an a.e. property along the second projection of a product measure. -/
theorem ae_prod_snd {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} {p : β → Prop} (h : ∀ᵐ y ∂ν, p y) :
    ∀ᵐ q ∂(μ.prod ν), p q.2 :=
  Measure.quasiMeasurePreserving_snd.ae h

private lemma aemeasurable_of_map_eq_noPointMass {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] [MeasurableSingletonClass β] [Nonempty β]
    {μ : Measure α} [IsProbabilityMeasure μ]
    {ν : Measure β} (hν : ∀ x : β, ν {x} = 0) {f : α → β} (hmap : μ.map f = ν) :
    AEMeasurable f μ := by
  by_contra hf
  have hdirac := Measure.map_of_not_aemeasurable_of_ne_zero hf (IsProbabilityMeasure.ne_zero μ)
  rw [hmap] at hdirac
  have h1 : ν {Classical.ofNonempty} = 1 := by
    rw [hdirac, Measure.dirac_apply' _ (measurableSet_singleton _)]
    simp
  rw [hν] at h1
  exact zero_ne_one h1

/-- Any map from a probability space with pushforward `radialPolynomialRadiusMeasure` is
a.e.-measurable. -/
theorem aemeasurable_of_map_eq_radialPolynomialRadiusMeasure {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [IsProbabilityMeasure μ] {f : α → ℝ}
    (hmap : μ.map f = radialPolynomialRadiusMeasure) : AEMeasurable f μ := by
  refine aemeasurable_of_map_eq_noPointMass (fun s ↦ ?_) hmap
  rw [radialPolynomialRadiusMeasure_def, withDensity_apply _ (measurableSet_singleton s)]
  exact setLIntegral_measure_zero _ _ (measure_singleton s)

/-- Any map from a probability space with pushforward `uniformUnitIntervalMeasure` is
a.e.-measurable. -/
theorem aemeasurable_of_map_eq_uniformUnitIntervalMeasure {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [IsProbabilityMeasure μ] {f : α → ℝ}
    (hmap : μ.map f = uniformUnitIntervalMeasure) : AEMeasurable f μ := by
  refine aemeasurable_of_map_eq_noPointMass (fun r ↦ ?_) hmap
  rw [uniformUnitIntervalMeasure_def, Measure.restrict_apply (measurableSet_singleton r)]
  exact measure_mono_null Set.inter_subset_left (measure_singleton r)

/-- Any map from a probability space with pushforward `firstCoordSphereLaw d hd` (`2 ≤ d`) is
a.e.-measurable. -/
theorem aemeasurable_of_map_eq_firstCoordSphereLaw {d : ℕ} (hd : 2 ≤ d)
    {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ] {f : α → ℝ}
    (hmap : μ.map f = firstCoordSphereLaw d (by omega)) : AEMeasurable f μ := by
  have hd1 : 1 ≤ d := by omega
  have hprob : IsProbabilityMeasure (firstCoordSphereLaw d hd1) :=
    isProbabilityMeasure_firstCoordSphereLaw hd1
  by_contra hf
  have hdirac := Measure.map_of_not_aemeasurable_of_ne_zero hf (IsProbabilityMeasure.ne_zero μ)
  rw [hmap] at hdirac
  set v : ℝ := Classical.ofNonempty
  have hv1 : (firstCoordSphereLaw d hd1) {v} = 1 := by
    rw [hdirac, Measure.dirac_apply' _ (measurableSet_singleton _)]
    simp
  by_cases hv0 : v = 0
  · rw [hv0] at hv1
    have hae := ae_abs_pos_firstCoordSphereLaw hd
    rw [ae_iff] at hae
    have h0 : (firstCoordSphereLaw d hd1) {0} = 0 :=
      measure_mono_null (fun x hx ↦ by simp at hx; simp [hx]) hae
    rw [h0] at hv1
    exact zero_ne_one hv1
  · have hsym : (firstCoordSphereLaw d hd1).map Neg.neg = firstCoordSphereLaw d hd1 :=
      isSymmetricMeasure_iff.mp (isSymmetricMeasure_firstCoordSphereLaw hd1)
    have hneg_eq : (firstCoordSphereLaw d hd1) {-v} = (firstCoordSphereLaw d hd1) {v} := by
      conv_lhs => rw [← hsym]
      rw [Measure.map_apply measurable_neg (measurableSet_singleton (-v))]
      congr 1; ext x; simp
    have hdisj : Disjoint ({v} : Set ℝ) {-v} :=
      Set.disjoint_singleton.mpr fun h ↦ hv0 (by linarith)
    have hunion : (firstCoordSphereLaw d hd1) ({v} ∪ {-v}) ≤ 1 :=
      (measure_mono (Set.subset_univ _)).trans (le_of_eq hprob.measure_univ)
    rw [measure_union hdisj (measurableSet_singleton (-v)), hneg_eq, hv1] at hunion
    norm_num at hunion

/-- Any map from a probability space with pushforward `uniformSphereMeasure d` (`1 ≤ d`) is
a.e.-measurable. -/
theorem aemeasurable_of_map_eq_uniformSphereMeasure {d : ℕ} (hd : 1 ≤ d)
    {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ]
    {f : α → EuclideanSpace ℝ (Fin d)} (hmap : μ.map f = uniformSphereMeasure d) :
    AEMeasurable f μ := by
  have hprob : IsProbabilityMeasure (uniformSphereMeasure d) :=
    isProbabilityMeasure_uniformSphereMeasure hd
  by_contra hf
  have hdirac := Measure.map_of_not_aemeasurable_of_ne_zero hf (IsProbabilityMeasure.ne_zero μ)
  rw [hmap] at hdirac
  set u : EuclideanSpace ℝ (Fin d) := Classical.ofNonempty
  have hu1 : (uniformSphereMeasure d) {u} = 1 := by
    rw [hdirac, Measure.dirac_apply' _ (measurableSet_singleton _)]
    simp
  have hnorm : ‖u‖ = 1 := by
    have hae := ae_norm_eq_one_uniformSphereMeasure hd
    rw [ae_iff] at hae
    by_contra hne
    have h0 : (uniformSphereMeasure d) {u} = 0 :=
      measure_mono_null (fun x hx ↦ by simp only [Set.mem_singleton_iff] at hx; rwa [hx]) hae
    rw [h0] at hu1
    exact zero_ne_one hu1
  have hune : -u ≠ u := by
    intro heq
    have h0 : u = 0 := by
      have h2u : (2 : ℝ) • u = 0 := by
        rw [two_smul]
        nth_rw 2 [← heq]
        exact add_neg_cancel u
      exact (smul_eq_zero.mp h2u).resolve_left (by norm_num)
    rw [h0, norm_zero] at hnorm
    exact zero_ne_one hnorm
  have hrad : (uniformSphereMeasure d).map (LinearIsometryEquiv.neg ℝ) = uniformSphereMeasure d :=
    isRadialMeasure_iff.mp (isRadialMeasure_uniformSphereMeasure d) (LinearIsometryEquiv.neg ℝ)
  have hneg_eq : (uniformSphereMeasure d) {-u} = (uniformSphereMeasure d) {u} := by
    conv_lhs => rw [← hrad]
    rw [Measure.map_apply (LinearIsometryEquiv.neg ℝ).continuous.measurable
      (measurableSet_singleton (-u))]
    congr 1; ext x; simp
  have hdisj : Disjoint ({u} : Set (EuclideanSpace ℝ (Fin d))) {-u} :=
    Set.disjoint_singleton.mpr hune.symm
  have hunion : (uniformSphereMeasure d) ({u} ∪ {-u}) ≤ 1 :=
    (measure_mono (Set.subset_univ _)).trans (le_of_eq hprob.measure_univ)
  rw [measure_union hdisj (measurableSet_singleton (-u)), hneg_eq, hu1] at hunion
  norm_num at hunion

end MeasureHelpers

/-! ### 4. Dimension-reduction lemma for `|V_d|` (Lemma 5) -/

section RadialAngularReduction

/-- **Lemma 5, distributional identity**: for every dimension `d > 2`,
$|V_d| \stackrel{\mathcal{D}}{=} B_d |V_2|$ where $B_d \ge 0$ is independent of $V_2$ and
$B_d^2 \sim \mathrm{Beta}(1, (d-2)/2)$. -/
theorem radial_angular_factor_law {d : ℕ} (hd : 2 < d) :
    (firstCoordSphereLaw d (by omega)).map abs =
      ((ProbabilityTheory.betaMeasure 1 (((d : ℝ) - 2) / 2)).prod
          ((firstCoordSphereLaw 2 (by omega)).map abs)).map
        (fun p : ℝ × ℝ ↦ Real.sqrt p.1 * p.2) :=
  firstCoordSphereLaw_abs_factorization hd

private lemma integrable_prod_mul_fst {Ω : Type*} [MeasurableSpace Ω]
    {μ_B : Measure ℝ} [IsProbabilityMeasure μ_B]
    (hB_nn : ∀ᵐ b ∂μ_B, 0 ≤ b) (hB_le : ∀ᵐ b ∂μ_B, b ≤ 1)
    {P : Measure Ω} [IsProbabilityMeasure P] {Z : Ω → ℝ} (hZ : Integrable Z P) :
    Integrable (fun p : ℝ × Ω ↦ p.1 * Z p.2) (μ_B.prod P) := by
  refine (hZ.norm.comp_snd μ_B).mono'
    (measurable_fst.aestronglyMeasurable.mul hZ.aestronglyMeasurable.comp_snd) ?_
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae hB_nn,
    Measure.quasiMeasurePreserving_fst.ae hB_le] with p hb0 hb1
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hb0]
  exact mul_le_of_le_one_left (abs_nonneg _) hb1

private lemma increasingConvexOrderRV_prod_mul_left {Ω₁ Ω₂ : Type*}
    [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    {μ_B : Measure ℝ} [IsProbabilityMeasure μ_B]
    (hB_nn : ∀ᵐ b ∂μ_B, 0 ≤ b) (hB_le : ∀ᵐ b ∂μ_B, b ≤ 1)
    {P₁ : Measure Ω₁} [IsProbabilityMeasure P₁] {X : Ω₁ → ℝ}
    {P₂ : Measure Ω₂} [IsProbabilityMeasure P₂] {Y : Ω₂ → ℝ}
    (hX_nn : ∀ᵐ ω ∂P₁, 0 ≤ X ω) (hY_nn : ∀ᵐ ω ∂P₂, 0 ≤ Y ω)
    (hicx : IncreasingConvexOrderRV P₁ X P₂ Y) :
    IncreasingConvexOrderRV (μ_B.prod P₁) (fun p : ℝ × Ω₁ ↦ p.1 * X p.2)
      (μ_B.prod P₂) (fun p : ℝ × Ω₂ ↦ p.1 * Y p.2) := by
  have hBX_int := integrable_prod_mul_fst hB_nn hB_le hicx.integrable_left
  have hBY_int := integrable_prod_mul_fst hB_nn hB_le hicx.integrable_right
  have hBX_nn : ∀ᵐ p ∂(μ_B.prod P₁), 0 ≤ p.1 * X p.2 :=
    (Measure.quasiMeasurePreserving_fst.ae hB_nn).and
      (Measure.quasiMeasurePreserving_snd.ae hX_nn) |>.mono fun _ h ↦ mul_nonneg h.1 h.2
  have hBY_nn : ∀ᵐ p ∂(μ_B.prod P₂), 0 ≤ p.1 * Y p.2 :=
    (Measure.quasiMeasurePreserving_fst.ae hB_nn).and
      (Measure.quasiMeasurePreserving_snd.ae hY_nn) |>.mono fun _ h ↦ mul_nonneg h.1 h.2
  rw [increasingConvexOrderRV_iff_stopLoss_nonneg hBX_int hBY_int hBX_nn hBY_nn]
  intro t ht
  have hslX : Integrable (fun p : ℝ × Ω₁ ↦ max (p.1 * X p.2 - t) 0) (μ_B.prod P₁) :=
    (hBX_int.sub (integrable_const t)).pos_part
  have hslY : Integrable (fun p : ℝ × Ω₂ ↦ max (p.1 * Y p.2 - t) 0) (μ_B.prod P₂) :=
    (hBY_int.sub (integrable_const t)).pos_part
  rw [integral_prod _ hslX, integral_prod _ hslY]
  refine integral_mono_ae hslX.integral_prod_left hslY.integral_prod_left ?_
  filter_upwards [hB_nn] with b hb
  rcases eq_or_lt_of_le hb with rfl | hb_pos
  · simp [max_eq_right (neg_nonpos.mpr ht)]
  · have hscale : ∀ (x : ℝ), max (b * x - t) 0 = b * max (x - t / b) 0 := by
      intro x
      have hsub : b * x - t = b * (x - t / b) := by
        rw [mul_sub, mul_div_cancel₀ _ hb_pos.ne']
      rw [hsub, mul_max_of_nonneg _ _ hb_pos.le, mul_zero]
    simp_rw [hscale (X _), hscale (Y _), integral_const_mul]
    exact mul_le_mul_of_nonneg_left
      ((increasingConvexOrderRV_iff_stopLoss hicx.integrable_left hicx.integrable_right).mp hicx
        (t / b)) hb_pos.le

private lemma identDistrib_mul_abs_firstCoord {d : ℕ} (hd : 2 < d)
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} [IsProbabilityMeasure P] {Z W : Ω → ℝ}
    (hZ_int : Integrable Z P) (hZW : ProbabilityTheory.IndepFun Z W P)
    (hW_law : P.map W = firstCoordSphereLaw 2 (by omega))
    {P' : Measure Ω'} [IsProbabilityMeasure P'] {Z' Wd : Ω' → ℝ}
    (hZ'_eq : ProbabilityTheory.IdentDistrib Z' Z P' P)
    (hZ'Wd : ProbabilityTheory.IndepFun Z' Wd P')
    (hWd_law : P'.map Wd = firstCoordSphereLaw d (by omega)) :
    ProbabilityTheory.IdentDistrib (fun ω' ↦ Z' ω' * |Wd ω'|)
      (fun p : ℝ × Ω ↦ p.1 * (Z p.2 * |W p.2|)) P'
      (((ProbabilityTheory.betaMeasure 1 (((d : ℝ) - 2) / 2)).map Real.sqrt).prod P) := by
  have hd1 : 1 ≤ d := by omega
  have hd_sub_pos : (0 : ℝ) < ((d : ℝ) - 2) / 2 := by
    have : (2 : ℝ) < (d : ℝ) := Nat.ofNat_lt_cast.mpr hd
    linarith
  let μ_Bsq : Measure ℝ := ProbabilityTheory.betaMeasure 1 (((d : ℝ) - 2) / 2)
  have : IsProbabilityMeasure μ_Bsq :=
    ProbabilityTheory.isProbabilityMeasureBeta zero_lt_one hd_sub_pos
  have hsqrt_meas : Measurable Real.sqrt := Real.continuous_sqrt.measurable
  let μ_B : Measure ℝ := μ_Bsq.map Real.sqrt
  have : IsProbabilityMeasure μ_B :=
    (Measure.isProbabilityMeasure_map_iff hsqrt_meas.aemeasurable).mpr inferInstance
  have hZ'_int : Integrable Z' P' := hZ'_eq.integrable_iff.mpr hZ_int
  have hW_meas : AEMeasurable W P := aemeasurable_of_map_eq_firstCoordSphereLaw (by omega) hW_law
  have hWd_meas : AEMeasurable Wd P' :=
    aemeasurable_of_map_eq_firstCoordSphereLaw (by omega) hWd_law
  refine ⟨hZ'_int.aemeasurable.mul (continuous_abs.aemeasurable.comp_aemeasurable hWd_meas),
    measurable_fst.aemeasurable.mul
      ((hZ_int.aemeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd).mul
        (continuous_abs.aemeasurable.comp_aemeasurable
          (hW_meas.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd))), ?_⟩
  have : IsProbabilityMeasure (P.map Z) :=
    (Measure.isProbabilityMeasure_map_iff hZ_int.aemeasurable).mpr inferInstance
  have : IsProbabilityMeasure (P'.map Z') :=
    (Measure.isProbabilityMeasure_map_iff hZ'_int.aemeasurable).mpr inferInstance
  have : IsProbabilityMeasure (P.map W) :=
    (Measure.isProbabilityMeasure_map_iff hW_meas).mpr inferInstance
  have : IsProbabilityMeasure (P'.map Wd) :=
    (Measure.isProbabilityMeasure_map_iff hWd_meas).mpr inferInstance
  have : IsProbabilityMeasure (firstCoordSphereLaw d hd1) :=
    isProbabilityMeasure_firstCoordSphereLaw hd1
  let ν₂ : Measure ℝ := (firstCoordSphereLaw 2 (by omega)).map abs
  have : IsProbabilityMeasure ν₂ := by
    have := isProbabilityMeasure_firstCoordSphereLaw (by omega : 1 ≤ 2)
    exact (Measure.isProbabilityMeasure_map_iff continuous_abs.aemeasurable).mpr inferInstance
  have h_lhs : P'.map (fun ω' ↦ Z' ω' * |Wd ω'|) =
      ((P.map Z).prod ((firstCoordSphereLaw d hd1).map abs)).map
        (fun q : ℝ × ℝ ↦ q.1 * q.2) := by
    have hcomp : (fun ω' ↦ Z' ω' * |Wd ω'|) =
        (fun q : ℝ × ℝ ↦ q.1 * |q.2|) ∘ (fun ω' ↦ (Z' ω', Wd ω')) := rfl
    rw [hcomp, ← AEMeasurable.map_map_of_aemeasurable (by fun_prop)
      (hZ'_int.aemeasurable.prodMk hWd_meas),
      (ProbabilityTheory.indepFun_iff_map_prod_eq_prod_map_map hZ'_int.aemeasurable hWd_meas).mp
        hZ'Wd,
      hZ'_eq.map_eq, hWd_law]
    have hcomp2 : (fun q : ℝ × ℝ ↦ q.1 * |q.2|) =
        (fun q : ℝ × ℝ ↦ q.1 * q.2) ∘ Prod.map id abs := rfl
    rw [hcomp2, ← Measure.map_map (by fun_prop) (measurable_id.prodMap continuous_abs.measurable),
      ← Measure.map_prod_map (P.map Z) (firstCoordSphereLaw d hd1)
        measurable_id continuous_abs.measurable, Measure.map_id]
  have h_rhs : (μ_B.prod P).map (fun p : ℝ × Ω ↦ p.1 * (Z p.2 * |W p.2|)) =
      ((P.map Z).prod ((firstCoordSphereLaw d hd1).map abs)).map
        (fun q : ℝ × ℝ ↦ q.1 * q.2) := by
    have hpair2 : P.map (fun ω ↦ (Z ω, |W ω|)) = (P.map Z).prod ν₂ := by
      have hcomp : (fun ω ↦ (Z ω, |W ω|)) = Prod.map id abs ∘ fun ω ↦ (Z ω, W ω) := rfl
      rw [hcomp, ← AEMeasurable.map_map_of_aemeasurable
        (measurable_id.prodMap continuous_abs.measurable).aemeasurable
        (hZ_int.aemeasurable.prodMk hW_meas),
        (ProbabilityTheory.indepFun_iff_map_prod_eq_prod_map_map hZ_int.aemeasurable hW_meas).mp
          hZW,
        ← Measure.map_prod_map (P.map Z) (P.map W) measurable_id continuous_abs.measurable,
        Measure.map_id, hW_law]
    have hfactor_d : (μ_B.prod ν₂).map (fun q : ℝ × ℝ ↦ q.1 * q.2) =
        (firstCoordSphereLaw d hd1).map abs := by
      have hcomp_sqrt : (fun q : ℝ × ℝ ↦ q.1 * q.2) ∘ Prod.map Real.sqrt id =
          fun q : ℝ × ℝ ↦ Real.sqrt q.1 * q.2 := rfl
      rw [radial_angular_factor_law hd, ← hcomp_sqrt,
        ← Measure.map_map (by fun_prop) (hsqrt_meas.prodMap measurable_id),
        ← Measure.map_prod_map μ_Bsq ν₂ hsqrt_meas measurable_id, Measure.map_id]
    have hcomp0 : (fun p : ℝ × Ω ↦ p.1 * (Z p.2 * |W p.2|)) =
        (fun t : ℝ × (ℝ × ℝ) ↦ t.1 * (t.2.1 * t.2.2)) ∘
          Prod.map id (fun ω ↦ (Z ω, |W ω|)) := rfl
    have hmeas_zw : AEMeasurable (fun ω ↦ (Z ω, |W ω|)) P :=
      hZ_int.aemeasurable.prodMk (continuous_abs.aemeasurable.comp_aemeasurable hW_meas)
    rw [hcomp0, ← AEMeasurable.map_map_of_aemeasurable (by fun_prop)
      (measurable_id.aemeasurable.prodMap hmeas_zw),
      ← Measure.map_prod_map_of_aemeasurable μ_B P measurable_id.aemeasurable hmeas_zw,
      Measure.map_id, hpair2]
    have hperm : (μ_B.prod ((P.map Z).prod ν₂)).map
        (fun t : ℝ × (ℝ × ℝ) ↦ (t.2.1, (t.1, t.2.2))) =
        (P.map Z).prod (μ_B.prod ν₂) := by
      have h1 : (fun t : ℝ × (ℝ × ℝ) ↦ (t.2.1, (t.1, t.2.2))) =
          ⇑MeasurableEquiv.prodAssoc ∘ Prod.map Prod.swap id ∘
            ⇑MeasurableEquiv.prodAssoc.symm := by
        ext ⟨b, r, v⟩ <;> rfl
      have hassoc1 := Measure.prodAssoc_prod (μ := μ_B) (ν := P.map Z) (τ := ν₂)
      have hassoc2 := Measure.prodAssoc_prod (μ := P.map Z) (ν := μ_B) (τ := ν₂)
      have hsymm1 : (μ_B.prod ((P.map Z).prod ν₂)).map ⇑MeasurableEquiv.prodAssoc.symm =
          (μ_B.prod (P.map Z)).prod ν₂ := by
        rw [← hassoc1, Measure.map_map MeasurableEquiv.prodAssoc.symm.measurable
          MeasurableEquiv.prodAssoc.measurable]
        simp [Measure.map_id]
      rw [h1, ← Measure.map_map MeasurableEquiv.prodAssoc.measurable
          ((measurable_swap.prodMap measurable_id).comp MeasurableEquiv.prodAssoc.symm.measurable),
        ← Measure.map_map (measurable_swap.prodMap measurable_id)
          MeasurableEquiv.prodAssoc.symm.measurable,
        hsymm1, ← Measure.map_prod_map _ _ measurable_swap measurable_id,
        Measure.prod_swap, Measure.map_id, hassoc2]
    have hcomp1 : (fun t : ℝ × (ℝ × ℝ) ↦ t.1 * (t.2.1 * t.2.2)) =
        ((fun q : ℝ × ℝ ↦ q.1 * q.2) ∘ Prod.map id (fun q : ℝ × ℝ ↦ q.1 * q.2)) ∘
          (fun t : ℝ × (ℝ × ℝ) ↦ (t.2.1, (t.1, t.2.2))) := by
      ext ⟨b, r, v⟩; dsimp; ring
    have hm1 :
        Measurable ((fun q : ℝ × ℝ ↦ q.1 * q.2) ∘ Prod.map id (fun q : ℝ × ℝ ↦ q.1 * q.2)) :=
      (by fun_prop : Measurable (fun q : ℝ × ℝ ↦ q.1 * q.2)).comp
        (measurable_id.prodMap (by fun_prop))
    rw [hcomp1, ← Measure.map_map hm1 (by fun_prop), hperm,
      ← Measure.map_map (by fun_prop) (measurable_id.prodMap (by fun_prop)),
      ← Measure.map_prod_map (P.map Z) (μ_B.prod ν₂) measurable_id (by fun_prop),
      Measure.map_id, hfactor_d]
  rw [h_lhs, h_rhs]

/-- **Lemma 5, order-preservation consequence**: for all `d > 2`
and nonnegative `L¹` random variables `R, S` independent of `V₂, V_d`,
$R|V_2| \lesssim_{\mathrm{icx}} S|V_2| \implies R|V_d| \lesssim_{\mathrm{icx}} S|V_d|$. -/
theorem radial_angular_factor_reduction {d : ℕ} (hd : 2 < d)
    {Ω₁ Ω₂ Ω₃ Ω₄ : Type*}
    [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] [MeasurableSpace Ω₃] [MeasurableSpace Ω₄]
    {P₁ : Measure Ω₁} [IsProbabilityMeasure P₁] {R V₂ : Ω₁ → ℝ}
    (hR_int : Integrable R P₁) (hR_nn : ∀ᵐ ω ∂P₁, 0 ≤ R ω)
    (hR_V₂ : ProbabilityTheory.IndepFun R V₂ P₁)
    (hV₂_law : P₁.map V₂ = firstCoordSphereLaw 2 (by omega))
    {P₂ : Measure Ω₂} [IsProbabilityMeasure P₂] {S V₂' : Ω₂ → ℝ}
    (hS_int : Integrable S P₂) (hS_nn : ∀ᵐ ω ∂P₂, 0 ≤ S ω)
    (hS_V₂' : ProbabilityTheory.IndepFun S V₂' P₂)
    (hV₂'_law : P₂.map V₂' = firstCoordSphereLaw 2 (by omega))
    {P₃ : Measure Ω₃} [IsProbabilityMeasure P₃] {R' Vd : Ω₃ → ℝ}
    (hR'_eq : ProbabilityTheory.IdentDistrib R' R P₃ P₁)
    (hR'_Vd : ProbabilityTheory.IndepFun R' Vd P₃)
    (hVd_law : P₃.map Vd = firstCoordSphereLaw d (by omega))
    {P₄ : Measure Ω₄} [IsProbabilityMeasure P₄] {S' Vd' : Ω₄ → ℝ}
    (hS'_eq : ProbabilityTheory.IdentDistrib S' S P₄ P₂)
    (hS'_Vd' : ProbabilityTheory.IndepFun S' Vd' P₄)
    (hVd'_law : P₄.map Vd' = firstCoordSphereLaw d (by omega))
    (hicx : IncreasingConvexOrderRV P₁ (fun ω ↦ R ω * |V₂ ω|) P₂ (fun ω ↦ S ω * |V₂' ω|)) :
    IncreasingConvexOrderRV P₃ (fun ω ↦ R' ω * |Vd ω|) P₄ (fun ω ↦ S' ω * |Vd' ω|) := by
  have hd_sub_pos : (0 : ℝ) < ((d : ℝ) - 2) / 2 := by
    have : (2 : ℝ) < (d : ℝ) := Nat.ofNat_lt_cast.mpr hd
    linarith
  have : IsProbabilityMeasure (ProbabilityTheory.betaMeasure 1 (((d : ℝ) - 2) / 2)) :=
    ProbabilityTheory.isProbabilityMeasureBeta zero_lt_one hd_sub_pos
  have hsqrt_meas : Measurable Real.sqrt := Real.continuous_sqrt.measurable
  let μ_B : Measure ℝ := (ProbabilityTheory.betaMeasure 1 (((d : ℝ) - 2) / 2)).map Real.sqrt
  have : IsProbabilityMeasure μ_B :=
    (Measure.isProbabilityMeasure_map_iff hsqrt_meas.aemeasurable).mpr inferInstance
  have hB_nn : ∀ᵐ b ∂μ_B, 0 ≤ b := by
    rw [ae_map_iff hsqrt_meas.aemeasurable measurableSet_Ici]
    exact ae_of_all _ Real.sqrt_nonneg
  have hB_le : ∀ᵐ b ∂μ_B, b ≤ 1 := by
    rw [ae_map_iff hsqrt_meas.aemeasurable measurableSet_Iic]
    filter_upwards [TauCeti.Probability.ae_mem_Ioo_betaMeasure 1 (((d : ℝ) - 2) / 2)] with x hx
    exact Real.sqrt_le_iff.mpr ⟨zero_le_one, by nlinarith [hx.2]⟩
  have hprod_icx := increasingConvexOrderRV_prod_mul_left hB_nn hB_le
    (hR_nn.mono fun _ h ↦ mul_nonneg h (abs_nonneg _))
    (hS_nn.mono fun _ h ↦ mul_nonneg h (abs_nonneg _)) hicx
  exact (IdentDistrib.increasingConvexOrderRV_iff
    (identDistrib_mul_abs_firstCoord hd hR_int hR_V₂ hV₂_law hR'_eq hR'_Vd hVd_law)
    (identDistrib_mul_abs_firstCoord hd hS_int hS_V₂' hV₂'_law hS'_eq hS'_Vd' hVd'_law)).mpr
    hprod_icx

end RadialAngularReduction

/-! ### 5. Radial order reductions (Propositions 3 and 4) -/

section RadialOrderReductions

/-- **Proposition 3, necessity direction**: if $R, S \ge 0$ a.s. and
$U_d, U_d' \sim \mathrm{Unif}(\mathbb{S}^{d-1})$ for $d \ge 1$, then
$R U_d \lesssim_{\mathrm{cx}} S U_d' \implies R \lesssim_{\mathrm{icx}} S$. -/
theorem increasingConvexOrderRV_of_convexOrderRV_smul_sphere {d : ℕ} (hd : 1 ≤ d)
    {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    {P₁ : Measure Ω₁} [IsProbabilityMeasure P₁]
    {R : Ω₁ → ℝ} (hR_nn : ∀ᵐ ω ∂P₁, 0 ≤ R ω)
    {U_d : Ω₁ → EuclideanSpace ℝ (Fin d)} (hUd_law : P₁.map U_d = uniformSphereMeasure d)
    {P₂ : Measure Ω₂} [IsProbabilityMeasure P₂]
    {S : Ω₂ → ℝ} (hS_nn : ∀ᵐ ω ∂P₂, 0 ≤ S ω)
    {U_d' : Ω₂ → EuclideanSpace ℝ (Fin d)} (hUd'_law : P₂.map U_d' = uniformSphereMeasure d)
    (hcx : ConvexOrderRV P₁ (fun ω ↦ R ω • U_d ω) P₂ (fun ω ↦ S ω • U_d' ω)) :
    IncreasingConvexOrderRV P₁ R P₂ S := by
  have hUd_meas : AEMeasurable U_d P₁ := aemeasurable_of_map_eq_uniformSphereMeasure hd hUd_law
  have hUd'_meas : AEMeasurable U_d' P₂ :=
    aemeasurable_of_map_eq_uniformSphereMeasure hd hUd'_law
  have hnorm_U : ∀ᵐ ω ∂P₁, ‖U_d ω‖ = 1 := by
    have hae := ae_norm_eq_one_uniformSphereMeasure hd
    rwa [← hUd_law, ae_map_iff (p := fun u : EuclideanSpace ℝ (Fin d) ↦ ‖u‖ = 1) hUd_meas
      (isClosed_eq continuous_norm continuous_const).measurableSet] at hae
  have hnorm_U' : ∀ᵐ ω ∂P₂, ‖U_d' ω‖ = 1 := by
    have hae := ae_norm_eq_one_uniformSphereMeasure hd
    rwa [← hUd'_law, ae_map_iff (p := fun u : EuclideanSpace ℝ (Fin d) ↦ ‖u‖ = 1) hUd'_meas
      (isClosed_eq continuous_norm continuous_const).measurableSet] at hae
  have hnorm_eq_R : (fun ω ↦ ‖R ω • U_d ω‖) =ᵐ[P₁] R := by
    filter_upwards [hR_nn, hnorm_U] with ω hR0 hU1
    rw [norm_smul, Real.norm_of_nonneg hR0, hU1, mul_one]
  have hnorm_eq_S : (fun ω ↦ ‖S ω • U_d' ω‖) =ᵐ[P₂] S := by
    filter_upwards [hS_nn, hnorm_U'] with ω hS0 hU1
    rw [norm_smul, Real.norm_of_nonneg hS0, hU1, mul_one]
  rw [increasingConvexOrderRV_iff_stopLoss
    ((integrable_congr hnorm_eq_R).mp hcx.integrable_left.norm)
    ((integrable_congr hnorm_eq_S).mp hcx.integrable_right.norm)]
  intro t
  let φ : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ max (‖x‖ - t) 0
  have hφ_conv : ConvexOn ℝ Set.univ φ := by
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
    dsimp only [φ]
    have htri : ‖a • x + b • y‖ - t ≤ a * (‖x‖ - t) + b * (‖y‖ - t) := by
      have hnorm : ‖a • x + b • y‖ ≤ a * ‖x‖ + b * ‖y‖ :=
        (norm_add_le _ _).trans (by rw [norm_smul, norm_smul, Real.norm_of_nonneg ha,
          Real.norm_of_nonneg hb])
      linarith [show a * t + b * t = t by rw [← add_mul, hab, one_mul]]
    have hle := add_le_add (mul_le_mul_of_nonneg_left (le_max_left (‖x‖ - t) 0) ha)
      (mul_le_mul_of_nonneg_left (le_max_left (‖y‖ - t) 0) hb)
    have hnn : 0 ≤ a * max (‖x‖ - t) 0 + b * max (‖y‖ - t) 0 :=
      add_nonneg (mul_nonneg ha (le_max_right _ _)) (mul_nonneg hb (le_max_right _ _))
    simpa only [smul_eq_mul] using max_le (htri.trans hle) hnn
  have hcx_le := hcx.integral_convexOn_le hφ_conv
    (hcx.integrable_left.norm.sub (integrable_const t)).pos_part
    (hcx.integrable_right.norm.sub (integrable_const t)).pos_part
  rw [integral_congr_ae (hnorm_eq_R.mono fun ω hω ↦ congrArg (fun x ↦ max (x - t) 0) hω),
    integral_congr_ae (hnorm_eq_S.mono fun ω hω ↦ congrArg (fun x ↦ max (x - t) 0) hω)] at hcx_le
  exact hcx_le

private lemma integrable_smul_sphere {d : ℕ} (hd1 : 1 ≤ d)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Z : Ω → ℝ} {U : Ω → EuclideanSpace ℝ (Fin d)}
    (hZ : Integrable Z P) (hU : AEMeasurable U P) (hU_law : P.map U = uniformSphereMeasure d) :
    Integrable (fun ω ↦ Z ω • U ω) P := by
  have hnormU : ∀ᵐ ω ∂P, ‖U ω‖ = 1 := by
    have hae := ae_norm_eq_one_uniformSphereMeasure hd1
    rwa [← hU_law, ae_map_iff (p := fun u : EuclideanSpace ℝ (Fin d) ↦ ‖u‖ = 1) hU
      (isClosed_eq continuous_norm continuous_const).measurableSet] at hae
  refine hZ.norm.mono' (hZ.aestronglyMeasurable.smul hU.aestronglyMeasurable) ?_
  filter_upwards [hnormU] with ω hU1
  rw [norm_smul, hU1, mul_one]

private lemma integrable_prod_mul_firstCoord {d : ℕ} (hd : 2 ≤ d) (hd1 : 1 ≤ d)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Z : Ω → ℝ} (hZ : Integrable Z P) :
    Integrable (fun p : ℝ × ℝ ↦ p.1 * p.2) ((P.map Z).prod (firstCoordSphereLaw d hd1)) := by
  have : IsProbabilityMeasure (firstCoordSphereLaw d hd1) :=
    isProbabilityMeasure_firstCoordSphereLaw hd1
  have : IsProbabilityMeasure (P.map Z) :=
    (Measure.isProbabilityMeasure_map_iff hZ.aemeasurable).mpr inferInstance
  have hZ_map : Integrable (id : ℝ → ℝ) (P.map Z) :=
    (integrable_map_measure aestronglyMeasurable_id hZ.aemeasurable).mpr hZ
  refine (hZ_map.norm.comp_fst (firstCoordSphereLaw d hd1)).mono'
    (measurable_fst.aestronglyMeasurable.mul measurable_snd.aestronglyMeasurable) ?_
  filter_upwards [Measure.quasiMeasurePreserving_snd.ae
    (ae_abs_lt_one_firstCoordSphereLaw hd)] with p hp
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) hp.le

private lemma identDistrib_inner_smul_sphere {d : ℕ} (hd1 : 1 ≤ d)
    {ξ : EuclideanSpace ℝ (Fin d)}
    (hlaw_inner : (uniformSphereMeasure d).map (fun u : EuclideanSpace ℝ (Fin d) ↦ ⟪ξ, u⟫) =
      firstCoordSphereLaw d hd1)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Z : Ω → ℝ} {U : Ω → EuclideanSpace ℝ (Fin d)}
    (hZ : Integrable Z P) (hZU : ProbabilityTheory.IndepFun Z U P)
    (hU_law : P.map U = uniformSphereMeasure d) :
    ProbabilityTheory.IdentDistrib (fun ω ↦ ⟪ξ, Z ω • U ω⟫) (fun p : ℝ × ℝ ↦ p.1 * p.2)
      P ((P.map Z).prod (firstCoordSphereLaw d hd1)) := by
  have hU : AEMeasurable U P := aemeasurable_of_map_eq_uniformSphereMeasure hd1 hU_law
  have hξ_meas : Measurable (fun u : EuclideanSpace ℝ (Fin d) ↦ ⟪ξ, u⟫) :=
    (innerSL ℝ ξ).continuous.measurable
  have hmeas_lhs : AEMeasurable (fun ω ↦ ⟪ξ, Z ω • U ω⟫) P := by
    have heq : (fun ω ↦ ⟪ξ, Z ω • U ω⟫) = fun ω ↦ Z ω * ⟪ξ, U ω⟫ := funext fun ω ↦ by
      simp [real_inner_smul_right]
    rw [heq]
    exact hZ.aemeasurable.mul (hξ_meas.comp_aemeasurable hU)
  refine ⟨hmeas_lhs, measurable_fst.aemeasurable.mul measurable_snd.aemeasurable, ?_⟩
  have hξU_meas : AEMeasurable (fun ω ↦ ⟪ξ, U ω⟫) P := hξ_meas.comp_aemeasurable hU
  have hξU_law : P.map (fun ω ↦ ⟪ξ, U ω⟫) = firstCoordSphereLaw d hd1 := by
    change P.map ((fun u : EuclideanSpace ℝ (Fin d) ↦ ⟪ξ, u⟫) ∘ U) = firstCoordSphereLaw d hd1
    rw [← hξ_meas.aemeasurable.map_map_of_aemeasurable hU, hU_law, hlaw_inner]
  have hfun_eq : (fun ω ↦ ⟪ξ, Z ω • U ω⟫) =
      (fun p : ℝ × ℝ ↦ p.1 * p.2) ∘ (fun ω ↦ (Z ω, ⟪ξ, U ω⟫)) := funext fun ω ↦ by
    simp [real_inner_smul_right]
  have hmul_meas : Measurable (fun p : ℝ × ℝ ↦ p.1 * p.2) := by fun_prop
  rw [hfun_eq, ← hmul_meas.aemeasurable.map_map_of_aemeasurable (hZ.aemeasurable.prodMk hξU_meas),
    (ProbabilityTheory.indepFun_iff_map_prod_eq_prod_map_map hZ.aemeasurable hξU_meas).mp
      (hZU.comp measurable_id hξ_meas),
    hξU_law]

/-- **Proposition 4, sufficiency direction**: for $d \ge 2$ and
nonnegative `L¹` radii $R, S$ independent of $U_d, U_d' \sim \mathrm{Unif}(\mathbb{S}^{d-1})$,
$R |V_d| \lesssim_{\mathrm{icx}} S |V_d| \implies R U_d \lesssim_{\mathrm{1d-proj-cx}} S U_d'$. -/
theorem projectedConvexOrderRV_smul_sphere_of_increasingConvexOrderRV_abs_firstCoord
    {d : ℕ} (hd : 2 ≤ d)
    {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    {P₁ : Measure Ω₁} [IsProbabilityMeasure P₁]
    {R : Ω₁ → ℝ} (hR_int : Integrable R P₁) (hR_nn : ∀ᵐ ω ∂P₁, 0 ≤ R ω)
    {U_d : Ω₁ → EuclideanSpace ℝ (Fin d)} (hRU_indep : ProbabilityTheory.IndepFun R U_d P₁)
    (hUd_law : P₁.map U_d = uniformSphereMeasure d)
    {P₂ : Measure Ω₂} [IsProbabilityMeasure P₂]
    {S : Ω₂ → ℝ} (hS_int : Integrable S P₂) (hS_nn : ∀ᵐ ω ∂P₂, 0 ≤ S ω)
    {U_d' : Ω₂ → EuclideanSpace ℝ (Fin d)} (hSU_indep : ProbabilityTheory.IndepFun S U_d' P₂)
    (hUd'_law : P₂.map U_d' = uniformSphereMeasure d)
    (hicx : IncreasingConvexOrderRV
      ((P₁.map R).prod (firstCoordSphereLaw d (by omega))) (fun p : ℝ × ℝ ↦ p.1 * |p.2|)
      ((P₂.map S).prod (firstCoordSphereLaw d (by omega))) (fun p : ℝ × ℝ ↦ p.1 * |p.2|)) :
    ProjectedConvexOrderRV P₁ (fun ω ↦ R ω • U_d ω) P₂ (fun ω ↦ S ω • U_d' ω) := by
  have hd1 : 1 ≤ d := by omega
  have hUd_meas : AEMeasurable U_d P₁ := aemeasurable_of_map_eq_uniformSphereMeasure hd1 hUd_law
  have hUd'_meas : AEMeasurable U_d' P₂ :=
    aemeasurable_of_map_eq_uniformSphereMeasure hd1 hUd'_law
  rw [projectedConvexOrderRV_iff_sphere
    (integrable_smul_sphere hd1 hR_int hUd_meas hUd_law)
    (integrable_smul_sphere hd1 hS_int hUd'_meas hUd'_law)]
  intro ξ hξ
  have hξ_norm : ‖ξ‖ = 1 := by simpa [Metric.mem_sphere] using hξ
  let i₀ : Fin d := ⟨0, hd1⟩
  let e₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single i₀ 1
  have horth_ξ : Orthonormal ℝ (({i₀} : Set (Fin d)).domRestrict (fun _ : Fin d ↦ ξ)) := by
    rw [orthonormal_iff_ite]
    rintro ⟨i, hi⟩ ⟨j, hj⟩
    simp only [Set.mem_singleton_iff] at hi hj
    have hij : (⟨i, hi⟩ : ({i₀} : Set (Fin d))) = ⟨j, hj⟩ := Subtype.ext (hi.trans hj.symm)
    simp [hij, hξ_norm]
  obtain ⟨b, hb⟩ := horth_ξ.exists_orthonormalBasis_extension_of_card_eq (by simp)
  let O : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d) :=
    (EuclideanSpace.basisFun (Fin d) ℝ).repr.trans b.repr.symm
  have hO_e₀ : O e₀ = ξ := by
    have he₀ : e₀ = EuclideanSpace.basisFun (Fin d) ℝ i₀ :=
      (EuclideanSpace.basisFun_apply (Fin d) ℝ i₀).symm
    rw [he₀]
    change b.repr.symm ((EuclideanSpace.basisFun (Fin d) ℝ).repr
      ((EuclideanSpace.basisFun (Fin d) ℝ) i₀)) = ξ
    rw [OrthonormalBasis.repr_self, OrthonormalBasis.repr_symm_single,
      hb i₀ (Set.mem_singleton i₀)]
  have hlaw_inner : (uniformSphereMeasure d).map (fun u : EuclideanSpace ℝ (Fin d) ↦ ⟪ξ, u⟫) =
      firstCoordSphereLaw d hd1 := by
    have hfun : (fun u : EuclideanSpace ℝ (Fin d) ↦ ⟪ξ, u⟫) =
        (fun w : EuclideanSpace ℝ (Fin d) ↦ (w.ofLp : Fin d → ℝ) i₀) ∘ ⇑O.symm := by
      ext u; simp only [Function.comp_apply]
      rw [← hO_e₀, LinearIsometryEquiv.inner_map_eq_flip, EuclideanSpace.inner_single_left]
      simp
    have hcoord_meas : Measurable (fun w : EuclideanSpace ℝ (Fin d) ↦ (w.ofLp : Fin d → ℝ) i₀) :=
      ((continuous_apply i₀).comp (PiLp.continuous_ofLp 2 _)).measurable
    rw [hfun, ← Measure.map_map hcoord_meas O.symm.continuous.measurable,
      isRadialMeasure_iff.mp (isRadialMeasure_uniformSphereMeasure d) O.symm,
      firstCoordSphereLaw_def]
  have : IsProbabilityMeasure (firstCoordSphereLaw d hd1) :=
    isProbabilityMeasure_firstCoordSphereLaw hd1
  have : IsProbabilityMeasure (P₁.map R) :=
    (Measure.isProbabilityMeasure_map_iff hR_int.aemeasurable).mpr inferInstance
  have : IsProbabilityMeasure (P₂.map S) :=
    (Measure.isProbabilityMeasure_map_iff hS_int.aemeasurable).mpr inferInstance
  have hsym_prod : ∀ {μ : Measure ℝ} [IsProbabilityMeasure μ],
      IsSymmetricRV (μ.prod (firstCoordSphereLaw d hd1)) (fun p : ℝ × ℝ ↦ p.1 * p.2) := by
    intro μ _
    rw [isSymmetricRV_iff]
    have hcomp : ((fun x : ℝ ↦ -x) ∘ fun p : ℝ × ℝ ↦ p.1 * p.2) =
        (fun p : ℝ × ℝ ↦ p.1 * p.2) ∘ Prod.map id (fun v : ℝ ↦ -v) := by
      ext ⟨r, v⟩; simp
    rw [Measure.map_map continuous_neg.measurable (by fun_prop), hcomp,
      ← Measure.map_map (by fun_prop) (measurable_id.prodMap continuous_neg.measurable),
      ← Measure.map_prod_map μ (firstCoordSphereLaw d hd1) measurable_id continuous_neg.measurable,
      Measure.map_id, isSymmetricMeasure_iff.mp (isSymmetricMeasure_firstCoordSphereLaw hd1)]
  have hcx_prod : ConvexOrderRV ((P₁.map R).prod (firstCoordSphereLaw d hd1))
      (fun p : ℝ × ℝ ↦ p.1 * p.2)
      ((P₂.map S).prod (firstCoordSphereLaw d hd1))
      (fun p : ℝ × ℝ ↦ p.1 * p.2) := by
    rw [convexOrderRV_iff_increasingConvexOrderRV_abs (integrable_prod_mul_firstCoord hd hd1 hR_int)
      hsym_prod (integrable_prod_mul_firstCoord hd hd1 hS_int) hsym_prod]
    have hae_R : (fun p : ℝ × ℝ ↦ |p.1 * p.2|) =ᵐ[(P₁.map R).prod (firstCoordSphereLaw d hd1)]
        fun p : ℝ × ℝ ↦ p.1 * |p.2| := by
      have hR_map_nn : ∀ᵐ r ∂(P₁.map R), 0 ≤ r := by
        rw [ae_map_iff hR_int.aemeasurable measurableSet_Ici]; exact hR_nn
      filter_upwards [Measure.quasiMeasurePreserving_fst.ae hR_map_nn] with p hp
      rw [abs_mul, abs_of_nonneg hp]
    have hae_S : (fun p : ℝ × ℝ ↦ |p.1 * p.2|) =ᵐ[(P₂.map S).prod (firstCoordSphereLaw d hd1)]
        fun p : ℝ × ℝ ↦ p.1 * |p.2| := by
      have hS_map_nn : ∀ᵐ s ∂(P₂.map S), 0 ≤ s := by
        rw [ae_map_iff hS_int.aemeasurable measurableSet_Ici]; exact hS_nn
      filter_upwards [Measure.quasiMeasurePreserving_fst.ae hS_map_nn] with p hp
      rw [abs_mul, abs_of_nonneg hp]
    rw [increasingConvexOrderRV_iff] at hicx ⊢
    rcases hicx with ⟨h1, h2, h3⟩
    refine ⟨(integrable_congr hae_R).mpr h1, (integrable_congr hae_S).mpr h2,
      fun φ hmono hconv ↦ ?_⟩
    have hle := h3 φ hmono hconv
    rw [extendedExpectation_def, extendedExpectation_def] at hle ⊢
    rw [lintegral_congr_ae
        (hae_R.mono fun p hp ↦ congrArg (fun x ↦ ENNReal.ofReal (max (φ x) 0)) hp),
      lintegral_congr_ae
        (hae_R.mono fun p hp ↦ congrArg (fun x ↦ ENNReal.ofReal (max (-φ x) 0)) hp),
      lintegral_congr_ae
        (hae_S.mono fun p hp ↦ congrArg (fun x ↦ ENNReal.ofReal (max (φ x) 0)) hp),
      lintegral_congr_ae
        (hae_S.mono fun p hp ↦ congrArg (fun x ↦ ENNReal.ofReal (max (-φ x) 0)) hp)]
    exact hle
  exact (IdentDistrib.convexOrderRV_iff
    (identDistrib_inner_smul_sphere hd1 hlaw_inner hR_int hRU_indep hUd_law)
    (identDistrib_inner_smul_sphere hd1 hlaw_inner hS_int hSU_indep hUd'_law)).mpr hcx_prod

end RadialOrderReductions

end Papers.arxiv_2610_07404
