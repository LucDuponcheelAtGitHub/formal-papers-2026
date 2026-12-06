module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chengyuan Deng, Jie Gao, Kevin Lu, Feng
   Luo, Cheng Xin, "Locality Sensitive Hashing in Hyperbolic Space", arXiv:2603.19724v1,
   https://arxiv.org/abs/2603.19724v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_19724.Defs
public import Papers.arxiv_2603_19724.DimReduction
public import Papers.arxiv_2603_19724.Hyperbolic2D
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
import CslibFrontier.DataStructure.NearNeighbor.Hamming
import CslibFrontier.Foundations.Probability.Gaussian.Multivariate
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Prod
import Papers.arxiv_2603_19724.HalfSpaceGeom

/-!
# Locality Sensitive Hashing for High-Dimensional Hyperbolic Space `ℍ^d`

Formalization of Section 4 of `arXiv:2603.19724`: Gaussian 2-stable projection from `ℍ^d` to `ℍ²`
followed by the `ℍ²` random geodesic hashing scheme, the integral collision bounds Lemma `lem:UB`
(`main.tex:638-655`) and Lemma `lem:LB` (`main.tex:658-675`), the rigorous numerical lower bound
`0.631 < α` giving `1 / α < 1.59`, and Theorem `thm:lsh-ub-general-d` (`main.tex:380-383`).

## Main definitions

* `Papers.«arxiv-2603.19724».halfNormalPDF`: the folded standard normal density
  `f(z) = (2 / √(2π)) exp (-z² / 2)` (`main.tex:628`).
* `Papers.«arxiv-2603.19724».projectedCollisionIntegral`: the Section 4 integral formula
  `∫_0^∞ f(z) (1 - F_{z₁, z₂}(s z) / w) dz` (`main.tex:634`).
* `Papers.«arxiv-2603.19724».alphaExact`: the exact constant
  `√(2/π)(1 - e^{-1/2}) + ∫_1^∞ f(z) dz ≈ 0.63125` (`main.tex:650-654`).
* `Papers.«arxiv-2603.19724».gaussianGeodesicMeasure`,
  `Papers.«arxiv-2603.19724».gaussianGeodesicHash`: the two-stage Gaussian-projection +
  `ℍ²`-geodesic-partition LSH family on `HyperbolicHalfSpace m`.

## Main results

* `Papers.«arxiv-2603.19724».alphaExact_gt`: rigorous proof that `631 / 1000 < alphaExact` (so
  `63 / 100 < alphaExact` and `1 / alphaExact < 159 / 100`).
* `Papers.«arxiv-2603.19724».projectedCollisionIntegral_le`: Lemma `lem:UB` (`main.tex:638-643`).
* `Papers.«arxiv-2603.19724».le_projectedCollisionIntegral`: Lemma `lem:LB` (`main.tex:658-662`).
* `Papers.«arxiv-2603.19724».lsh_ub_general_d_gaussian`: Theorem `thm:lsh-ub-general-d` via the
  Section 4 Gaussian-projection + `ℍ²`-geodesic scheme for all `c ≥ 1.59` (`c > 1 / 0.63`).
* `Papers.«arxiv-2603.19724».section4_gaussian_small_c_counterexample`: concrete witness showing
  that the Section 4 integral fails `p(cr) < p(r)` for small `c` (e.g. `c = 11 / 10 < √(π / 2)`),
  explaining why the authors' proof requires `c ≥ 1 / α ≈ 1.59` (`main.tex:681`).
* `Papers.«arxiv-2603.19724».lsh_ub_general_d`: full `c > 1` statement of Theorem
  `thm:lsh-ub-general-d` (`main.tex:380-383`) on any bounded hyperbolic ball
  `closedBall (basepoint (d - 1)) R₀ ⊆ ℍ^d`.
-/

public section

namespace Papers.arxiv_2603_19724

open MeasureTheory ProbabilityTheory Real Set Metric
open scoped ENNReal NNReal RealInnerProductSpace

/-! ### Half-Normal Density, Exact Constant `α`, and Concavity of `arcosh` -/

/-- The probability density function of `|Z|` for `Z ∼ N(0, 1)`:
`f(z) = (2 / √(2π)) exp(-z² / 2)` (`main.tex:628`). -/
noncomputable def halfNormalPDF (z : ℝ) : ℝ :=
  (2 / √(2 * Real.pi)) * Real.exp (-(z ^ 2) / 2)

theorem halfNormalPDF_eq_two_mul_gaussianPDFReal (z : ℝ) :
    halfNormalPDF z = 2 * gaussianPDFReal 0 1 z := by
  simp only [halfNormalPDF, gaussianPDFReal, sub_zero, NNReal.coe_one, mul_one]
  ring

theorem halfNormalPDF_nonneg (z : ℝ) : 0 ≤ halfNormalPDF z := by
  unfold halfNormalPDF; positivity

@[fun_prop]
theorem continuous_halfNormalPDF : Continuous halfNormalPDF := by
  unfold halfNormalPDF; fun_prop

/-- Bridge between the half-line integral against `halfNormalPDF` and expectation under the
standard Gaussian measure `gaussianReal 0 1` for even functions `g`. -/
theorem setIntegral_Ioi_halfNormalPDF_eq_gaussianReal {g : ℝ → ℝ} (heven : ∀ z, g (-z) = g z)
    (hint : Integrable g (gaussianReal 0 1)) :
    ∫ z in Ioi (0 : ℝ), halfNormalPDF z * g z = ∫ z, g z ∂(gaussianReal 0 1) := by
  have hint_vol : Integrable (fun z => gaussianPDFReal 0 1 z * g z) volume := by
    have h := (integrable_withDensity_iff (measurable_gaussianPDF 0 1)
      (ae_of_all _ fun z => gaussianPDF_lt_top)).mp
      (by rwa [← gaussianReal_of_var_ne_zero 0 one_ne_zero])
    simpa [gaussianPDF, ENNReal.toReal_ofReal (gaussianPDFReal_nonneg 0 1 _), mul_comm] using h
  have hg_eq : ∫ z, g z ∂(gaussianReal 0 1) = ∫ z, gaussianPDFReal 0 1 z * g z := by
    rw [gaussianReal_of_var_ne_zero 0 one_ne_zero, integral_withDensity_eq_integral_toReal_smul
      (measurable_gaussianPDF 0 1) (ae_of_all _ fun _ => gaussianPDF_lt_top)]
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    simp [gaussianPDF, ENNReal.toReal_ofReal (gaussianPDFReal_nonneg 0 1 z)]
  rw [hg_eq]
  have hsplit : ∫ z, gaussianPDFReal 0 1 z * g z =
      (∫ z in Iic (0 : ℝ), gaussianPDFReal 0 1 z * g z) +
        (∫ z in Ioi (0 : ℝ), gaussianPDFReal 0 1 z * g z) := by
    rw [← setIntegral_union (Iic_disjoint_Ioi le_rfl) measurableSet_Ioi
      hint_vol.integrableOn hint_vol.integrableOn, Iic_union_Ioi, Measure.restrict_univ]
  have hsym : ∫ z in Iic (0 : ℝ), gaussianPDFReal 0 1 z * g z =
      ∫ z in Ioi (0 : ℝ), gaussianPDFReal 0 1 z * g z := by
    have hneg := integral_comp_neg_Ioi (c := (0 : ℝ)) (fun z => gaussianPDFReal 0 1 z * g z)
    rw [neg_zero] at hneg
    rw [← hneg]
    refine setIntegral_congr_fun measurableSet_Ioi fun z _ => ?_
    have hpdf : gaussianPDFReal 0 1 (-z) = gaussianPDFReal 0 1 z := by
      simp [gaussianPDFReal]
    rw [hpdf, heven z]
  rw [hsplit, hsym, ← two_mul, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun z _ => ?_
  rw [halfNormalPDF_eq_two_mul_gaussianPDFReal, mul_assoc]

/-- The half-normal density integrates to `1` over `(0, ∞)`. -/
theorem setIntegral_Ioi_halfNormalPDF :
    ∫ z in Ioi (0 : ℝ), halfNormalPDF z = 1 := by
  have h := setIntegral_Ioi_halfNormalPDF_eq_gaussianReal (g := fun _ => (1 : ℝ))
    (fun _ => rfl) (integrable_const 1)
  simpa using h

/-- Concavity tangent upper bound for `Real.arcosh`: for `1 < x₀` and `1 ≤ x`,
`arcosh x ≤ arcosh x₀ + (√(x₀² - 1))⁻¹ * (x - x₀)` (`main.tex:668-669`). -/
theorem arcosh_le_tangent {x₀ x : ℝ} (hx₀ : 1 < x₀) (hx : 1 ≤ x) :
    Real.arcosh x ≤ Real.arcosh x₀ + (√(x₀ ^ 2 - 1))⁻¹ * (x - x₀) := by
  set g : ℝ → ℝ := fun t => Real.arcosh x₀ + (√(x₀ ^ 2 - 1))⁻¹ * (t - x₀) - Real.arcosh t
  have hcont : ContinuousOn g (Ici 1) :=
    ((continuous_const.add (continuous_const.mul (continuous_id.sub continuous_const))).continuousOn
      ).sub Real.continuousOn_arcosh
  have hderiv (t : ℝ) (ht : 1 < t) :
      HasDerivAt g ((√(x₀ ^ 2 - 1))⁻¹ - (√(t ^ 2 - 1))⁻¹) t := by
    have h1 : HasDerivAt (fun y : ℝ => Real.arcosh x₀ + (√(x₀ ^ 2 - 1))⁻¹ * (y - x₀))
        ((√(x₀ ^ 2 - 1))⁻¹) t := by
      simpa using (((hasDerivAt_id t).sub_const x₀).const_mul (√(x₀ ^ 2 - 1))⁻¹).const_add
        (Real.arcosh x₀)
    exact h1.sub (Real.hasDerivAt_arcosh ht)
  have hg0 : g x₀ = 0 := by simp [g]
  rcases le_total x x₀ with hle | hge
  · have hanti : AntitoneOn g (Icc 1 x₀) := by
      apply antitoneOn_of_deriv_nonpos (convex_Icc 1 x₀) (hcont.mono Icc_subset_Ici_self)
      · intro t ht
        rw [interior_Icc] at ht
        exact (hderiv t ht.1).differentiableAt.differentiableWithinAt
      · intro t ht
        rw [interior_Icc] at ht
        rw [(hderiv t ht.1).deriv, sub_nonpos]
        have hpos : 0 < √(t ^ 2 - 1) := Real.sqrt_pos.mpr (by nlinarith [ht.1])
        exact inv_anti₀ hpos (Real.sqrt_le_sqrt (by nlinarith [ht.1, ht.2]))
    have h := hanti ⟨hx, hle⟩ ⟨hx₀.le, le_rfl⟩ hle
    dsimp only [g] at h hg0
    linarith
  · have hmono : MonotoneOn g (Ici x₀) := by
      apply monotoneOn_of_deriv_nonneg (convex_Ici x₀)
        (hcont.mono (Ici_subset_Ici.mpr hx₀.le))
      · intro t ht
        rw [interior_Ici] at ht
        exact (hderiv t (hx₀.trans ht)).differentiableAt.differentiableWithinAt
      · intro t ht
        rw [interior_Ici] at ht
        have ht' : x₀ < t := mem_Ioi.mp ht
        rw [(hderiv t (hx₀.trans ht')).deriv, sub_nonneg]
        have hpos : 0 < √(x₀ ^ 2 - 1) := Real.sqrt_pos.mpr (by nlinarith [hx₀])
        exact inv_anti₀ hpos (Real.sqrt_le_sqrt (by nlinarith [hx₀, ht']))
    have h := hmono (le_refl x₀) hge hge
    dsimp only [g] at h hg0
    linarith

/-- Pointwise quadratic upper bound on `F_{z₁, z₂}(s * z)` from concavity of `arcosh`
(`main.tex:670`). -/
theorem halfSpaceDistF_mul_le_tangent {z₁ z₂ s : ℝ} (hz₁ : 0 < z₁) (hz₂ : 0 < z₂) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ t : ℝ, halfSpaceDistF z₁ z₂ (s * t) ≤ halfSpaceDistF z₁ z₂ s + C * (t ^ 2 - 1) := by
  by_cases h0 : s ^ 2 + (z₁ - z₂) ^ 2 = 0
  · have hs : s = 0 := by nlinarith [sq_nonneg (z₁ - z₂)]
    refine ⟨0, le_rfl, fun t => ?_⟩
    simp [hs]
  · set x₀ := 1 + (s ^ 2 + (z₁ - z₂) ^ 2) / (2 * z₁ * z₂)
    have hpos_num : 0 < s ^ 2 + (z₁ - z₂) ^ 2 :=
      lt_of_le_of_ne (by positivity) (Ne.symm h0)
    have hx₀ : 1 < x₀ := by
      dsimp only [x₀]
      have : 0 < (s ^ 2 + (z₁ - z₂) ^ 2) / (2 * z₁ * z₂) := by positivity
      linarith
    set C := (√(x₀ ^ 2 - 1))⁻¹ * (s ^ 2 / (2 * z₁ * z₂))
    have hC : 0 ≤ C := by positivity
    refine ⟨C, hC, fun t => ?_⟩
    set x := 1 + ((s * t) ^ 2 + (z₁ - z₂) ^ 2) / (2 * z₁ * z₂)
    have hx : 1 ≤ x := by
      dsimp only [x]
      have : 0 ≤ ((s * t) ^ 2 + (z₁ - z₂) ^ 2) / (2 * z₁ * z₂) := by positivity
      linarith
    have htan := arcosh_le_tangent hx₀ hx
    have hdiff : x - x₀ = (s ^ 2 / (2 * z₁ * z₂)) * (t ^ 2 - 1) := by
      dsimp only [x, x₀]; ring
    rw [hdiff, ← mul_assoc] at htan
    simpa only [halfSpaceDistF_eq_arcosh] using htan

/-- `z ↦ halfSpaceDistF z₁ z₂ (s * z)` is integrable under `gaussianReal 0 1`. -/
theorem integrable_halfSpaceDistF_gaussianReal {z₁ z₂ : ℝ} (hz₁ : 0 < z₁) (hz₂ : 0 < z₂)
    (s : ℝ) : Integrable (fun z : ℝ => halfSpaceDistF z₁ z₂ (s * z)) (gaussianReal 0 1) := by
  obtain ⟨C, hC, hle⟩ := halfSpaceDistF_mul_le_tangent hz₁ hz₂ (s := s)
  have hsq : Integrable (fun z : ℝ => z ^ 2) (gaussianReal 0 1) := by
    have h := (memLp_id_gaussianReal (μ := 0) (v := 1) 2).integrable_sq
    simpa using h
  have hdom : Integrable (fun z : ℝ => halfSpaceDistF z₁ z₂ s + C * (z ^ 2 - 1))
      (gaussianReal 0 1) :=
    (integrable_const _).add ((hsq.sub (integrable_const 1)).const_mul C)
  have hcont : Continuous (fun z : ℝ => halfSpaceDistF z₁ z₂ (s * z)) :=
    (continuous_halfSpaceDistF_right hz₁ hz₂).comp (continuous_const.mul continuous_id)
  refine Integrable.mono' hdom hcont.aestronglyMeasurable (ae_of_all _ fun z => ?_)
  rw [Real.norm_of_nonneg (halfSpaceDistF_nonneg hz₁ hz₂ _)]
  exact hle z

private lemma halfNormal_const_eq : 2 / √(2 * Real.pi) = √(2 / Real.pi) := by
  rw [Real.sqrt_mul zero_le_two, Real.sqrt_div zero_le_two]
  have hs2 : √2 ≠ 0 := (Real.sqrt_pos.mpr two_pos).ne'
  have hsp : √Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  field_simp
  rw [Real.sq_sqrt zero_le_two]

private lemma integrable_halfNormalPDF : Integrable halfNormalPDF volume := by
  have h' := (integrable_withDensity_iff (measurable_gaussianPDF 0 1)
    (ae_of_all _ fun z => gaussianPDF_lt_top)).mp
    (by rw [← gaussianReal_of_var_ne_zero 0 one_ne_zero]; exact integrable_const (1 : ℝ))
  convert h'.const_mul 2 using 1
  funext z
  simp [halfNormalPDF_eq_two_mul_gaussianPDFReal, gaussianPDF,
    ENNReal.toReal_ofReal (gaussianPDFReal_nonneg 0 1 z)]

private lemma hasDerivAt_halfNormal_antideriv (x : ℝ) :
    HasDerivAt (fun t : ℝ => -√(2 / Real.pi) * Real.exp (-(t ^ 2) / 2))
      (halfNormalPDF x * x) x := by
  have h1 : HasDerivAt (fun t : ℝ => -(t ^ 2) / 2) (-x) x := by
    refine (((hasDerivAt_pow 2 x).neg).div_const 2).congr_deriv ?_; ring
  refine (((Real.hasDerivAt_exp _).comp x h1).const_mul (-√(2 / Real.pi))).congr_deriv ?_
  rw [halfNormalPDF, halfNormal_const_eq]; ring

private lemma setIntegral_Ioc_halfNormalPDF_mul_id :
    ∫ z in Ioc (0 : ℝ) 1, halfNormalPDF z * z =
      √(2 / Real.pi) * (1 - Real.exp (-(1 / 2 : ℝ))) := by
  rw [← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x _ => hasDerivAt_halfNormal_antideriv x)
      ((continuous_halfNormalPDF.mul continuous_id).intervalIntegrable _ _)]
  norm_num
  ring

/-- The exact constant `α = √(2/π)(1 - e^{-1/2}) + ∫_1^∞ f(z) dz ≈ 0.63125` (`main.tex:650-654`).
-/
noncomputable def alphaExact : ℝ :=
  √(2 / Real.pi) * (1 - Real.exp (-(1 / 2 : ℝ))) + ∫ z in Ioi (1 : ℝ), halfNormalPDF z

/-- Quartic Taylor upper bound `exp (-u) ≤ 1 - u + u²/2 - u³/6 + u⁴/24` for `u ≥ 0`. -/
private lemma exp_neg_le_quartic {u : ℝ} (hu : 0 ≤ u) :
    Real.exp (-u) ≤ 1 - u + u ^ 2 / 2 - u ^ 3 / 6 + u ^ 4 / 24 := by
  have h1 (t : ℝ) (ht : 0 ≤ t) : 0 ≤ -1 + t + Real.exp (-t) := by
    linarith [Real.add_one_le_exp (-t)]
  have h2 (t : ℝ) (ht : 0 ≤ t) : 0 ≤ 1 - t + t ^ 2 / 2 - Real.exp (-t) := by
    have hm : MonotoneOn (fun x : ℝ => 1 - x + x ^ 2 / 2 - Real.exp (-x)) (Ici 0) := by
      apply monotoneOn_of_deriv_nonneg (convex_Ici 0) (by fun_prop) (by fun_prop)
      intro x hx
      have hd : HasDerivAt (fun y : ℝ => 1 - y + y ^ 2 / 2 - Real.exp (-y))
          (-1 + x + Real.exp (-x)) x := by
        have h := (((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)).add
          (((hasDerivAt_pow 2 x).div_const 2))).sub ((Real.hasDerivAt_exp (-x)).comp x
            (hasDerivAt_neg x))
        refine h.congr_deriv ?_; ring
      rw [hd.deriv]
      exact h1 x (interior_subset hx)
    have := hm (le_refl 0) ht ht
    simpa using this
  have h3 (t : ℝ) (ht : 0 ≤ t) : 0 ≤ -1 + t - t ^ 2 / 2 + t ^ 3 / 6 + Real.exp (-t) := by
    have hm : MonotoneOn (fun x : ℝ => -1 + x - x ^ 2 / 2 + x ^ 3 / 6 + Real.exp (-x)) (Ici 0) := by
      apply monotoneOn_of_deriv_nonneg (convex_Ici 0) (by fun_prop) (by fun_prop)
      intro x hx
      have hd : HasDerivAt (fun y : ℝ => -1 + y - y ^ 2 / 2 + y ^ 3 / 6 + Real.exp (-y))
          (1 - x + x ^ 2 / 2 - Real.exp (-x)) x := by
        have h := ((((hasDerivAt_const x (-1 : ℝ)).add (hasDerivAt_id x)).sub
          ((hasDerivAt_pow 2 x).div_const 2)).add ((hasDerivAt_pow 3 x).div_const 6)).add
          ((Real.hasDerivAt_exp (-x)).comp x (hasDerivAt_neg x))
        refine h.congr_deriv ?_; ring
      rw [hd.deriv]
      exact h2 x (interior_subset hx)
    have := hm (le_refl 0) ht ht
    simpa using this
  have hm : MonotoneOn
      (fun x : ℝ => 1 - x + x ^ 2 / 2 - x ^ 3 / 6 + x ^ 4 / 24 - Real.exp (-x)) (Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0) (by fun_prop) (by fun_prop)
    intro x hx
    have hd : HasDerivAt
        (fun y : ℝ => 1 - y + y ^ 2 / 2 - y ^ 3 / 6 + y ^ 4 / 24 - Real.exp (-y))
        (-1 + x - x ^ 2 / 2 + x ^ 3 / 6 + Real.exp (-x)) x := by
      have h := (((((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)).add
        ((hasDerivAt_pow 2 x).div_const 2)).sub ((hasDerivAt_pow 3 x).div_const 6)).add
        ((hasDerivAt_pow 4 x).div_const 24)).sub ((Real.hasDerivAt_exp (-x)).comp x
          (hasDerivAt_neg x))
      refine h.congr_deriv ?_; ring
    rw [hd.deriv]
    exact h3 x (interior_subset hx)
  have h4 := hm (le_refl 0) hu hu
  simp only [sub_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, add_zero,
    neg_zero, Real.exp_zero, sub_self] at h4
  linarith

/-- Rigorous numerical lower bound `631 / 1000 < alphaExact` (hence `0.63 < alphaExact` and
`1 / alphaExact < 1.59`). -/
theorem alphaExact_gt : (631 : ℝ) / 1000 < alphaExact := by
  have hpi_lo : (3.141592 : ℝ) < Real.pi := Real.pi_gt_d6
  have hpi_hi : Real.pi < (3.1416 : ℝ) := Real.pi_lt_d4
  have hsqrt_lo : (79788 : ℝ) / 100000 < √(2 / Real.pi) := by
    rw [Real.lt_sqrt (by norm_num), lt_div_iff₀ Real.pi_pos]
    nlinarith
  have hsqrt_hi : √(2 / Real.pi) < (79789 : ℝ) / 100000 := by
    rw [Real.sqrt_lt' (by norm_num), div_lt_iff₀ Real.pi_pos]
    nlinarith
  -- Part 1: `√(2/π) * (1 - exp (-1/2)) > 31393 / 100000`
  have hexp_half : (6331 : ℝ) / 3840 ≤ Real.exp (1 / 2) := by
    have h := Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ 1 / 2 by norm_num) 6
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h
    norm_num at h
    exact h
  have h1m_exp : (2491 : ℝ) / 6331 ≤ 1 - Real.exp (-(1 / 2 : ℝ)) := by
    rw [Real.exp_neg]
    have hinv : (Real.exp (1 / 2))⁻¹ ≤ (3840 : ℝ) / 6331 := by
      rw [inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
      linarith
    linarith
  have hpart1 : (31393 : ℝ) / 100000 < √(2 / Real.pi) * (1 - Real.exp (-(1 / 2 : ℝ))) := by
    have h1 : (79788 : ℝ) / 100000 * ((2491 : ℝ) / 6331) <
        √(2 / Real.pi) * ((2491 : ℝ) / 6331) :=
      mul_lt_mul_of_pos_right hsqrt_lo (by norm_num)
    have h2 : √(2 / Real.pi) * ((2491 : ℝ) / 6331) ≤
        √(2 / Real.pi) * (1 - Real.exp (-(1 / 2 : ℝ))) :=
      mul_le_mul_of_nonneg_left h1m_exp (Real.sqrt_nonneg _)
    linarith
  -- Part 2: `∫ z in Ioi 1, halfNormalPDF z = 1 - ∫ z in 0..1, halfNormalPDF z > 31728 / 100000`
  have hint_pdf : IntegrableOn halfNormalPDF (Ioi (0 : ℝ)) volume :=
    integrable_halfNormalPDF.integrableOn
  have hsplit : ∫ z in Ioi (0 : ℝ), halfNormalPDF z =
      (∫ z in Ioc (0 : ℝ) 1, halfNormalPDF z) + (∫ z in Ioi (1 : ℝ), halfNormalPDF z) := by
    rw [← setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
      (hint_pdf.mono_set Ioc_subset_Ioi_self) (hint_pdf.mono_set (Ioi_subset_Ioi zero_le_one)),
      Ioc_union_Ioi_eq_Ioi zero_le_one]
  have hIoc_le : ∫ z in Ioc (0 : ℝ) 1, halfNormalPDF z ≤
      √(2 / Real.pi) * ((103499 : ℝ) / 120960) := by
    rw [← intervalIntegral.integral_of_le zero_le_one]
    have hrewrite : ∫ z in (0 : ℝ)..1, halfNormalPDF z =
        √(2 / Real.pi) * ∫ z in (0 : ℝ)..1, Real.exp (-(z ^ 2) / 2) := by
      simp only [halfNormalPDF, halfNormal_const_eq, intervalIntegral.integral_const_mul]
    rw [hrewrite]
    refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
    have hcont_poly : Continuous
        (fun z : ℝ => 1 - z ^ 2 / 2 + z ^ 4 / 8 - z ^ 6 / 48 + z ^ 8 / 384) := by fun_prop
    have hpoly : ∫ z in (0 : ℝ)..1,
        (1 - z ^ 2 / 2 + z ^ 4 / 8 - z ^ 6 / 48 + z ^ 8 / 384) = (103499 : ℝ) / 120960 := by
      have hd (x : ℝ) : HasDerivAt
          (fun t : ℝ => t - t ^ 3 / 6 + t ^ 5 / 40 - t ^ 7 / 336 + t ^ 9 / 3456)
          (1 - x ^ 2 / 2 + x ^ 4 / 8 - x ^ 6 / 48 + x ^ 8 / 384) x := by
        have h := ((((hasDerivAt_id x).sub ((hasDerivAt_pow 3 x).div_const 6)).add
          ((hasDerivAt_pow 5 x).div_const 40)).sub ((hasDerivAt_pow 7 x).div_const 336)).add
          ((hasDerivAt_pow 9 x).div_const 3456)
        refine h.congr_deriv ?_; ring
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x)
        (hcont_poly.intervalIntegrable _ _)]
      norm_num
    rw [← hpoly]
    refine intervalIntegral.integral_mono_on zero_le_one
      ((by fun_prop : Continuous fun z : ℝ => Real.exp (-(z ^ 2) / 2)).intervalIntegrable _ _)
      (hcont_poly.intervalIntegrable _ _) fun z _ => ?_
    have hq := exp_neg_le_quartic (show 0 ≤ z ^ 2 / 2 by positivity)
    have heq : -(z ^ 2) / 2 = -(z ^ 2 / 2) := by ring
    rw [heq]
    linarith [show 1 - z ^ 2 / 2 + (z ^ 2 / 2) ^ 2 / 2 - (z ^ 2 / 2) ^ 3 / 6 +
        (z ^ 2 / 2) ^ 4 / 24 = 1 - z ^ 2 / 2 + z ^ 4 / 8 - z ^ 6 / 48 + z ^ 8 / 384 by ring]
  have hpart2 : (31728 : ℝ) / 100000 < ∫ z in Ioi (1 : ℝ), halfNormalPDF z := by
    rw [setIntegral_Ioi_halfNormalPDF] at hsplit
    have h1 : ∫ z in Ioc (0 : ℝ) 1, halfNormalPDF z < (68272 : ℝ) / 100000 := by
      have : √(2 / Real.pi) * ((103499 : ℝ) / 120960) < (68272 : ℝ) / 100000 := by nlinarith
      linarith
    linarith
  unfold alphaExact
  linarith

/-! ### Lemmas `lem:UB` (`main.tex:638-655`) and `lem:LB` (`main.tex:658-675`) -/

/-- The Section 4 integral collision probability formula (`main.tex:634`):
`p(r) = ∫_0^∞ f(z) (1 - F_{z₁, z₂}(s z) / w) dz`. -/
noncomputable def projectedCollisionIntegral (z₁ z₂ s w : ℝ) : ℝ :=
  ∫ z in Ioi (0 : ℝ), halfNormalPDF z * (1 - halfSpaceDistF z₁ z₂ (s * z) / w)

/-- Expectation of `F_{z₁, z₂}(s |Z|)` under `Z ∼ N(0, 1)` equals the half-normal integral
`∫_0^∞ f(z) F_{z₁, z₂}(s z) dz`. -/
theorem setIntegral_halfSpaceDistF_eq_gaussianReal {z₁ z₂ : ℝ} (hz₁ : 0 < z₁) (hz₂ : 0 < z₂)
    (s : ℝ) :
    ∫ z in Ioi (0 : ℝ), halfNormalPDF z * halfSpaceDistF z₁ z₂ (s * z) =
      ∫ z, halfSpaceDistF z₁ z₂ (s * z) ∂(gaussianReal 0 1) :=
  setIntegral_Ioi_halfNormalPDF_eq_gaussianReal
    (fun z => by rw [mul_neg, halfSpaceDistF_neg])
    (integrable_halfSpaceDistF_gaussianReal hz₁ hz₂ s)

/-- Exact identity `projectedCollisionIntegral z₁ z₂ s w = 1 - E[F_{z₁, z₂}(s Z)] / w`. -/
theorem projectedCollisionIntegral_eq_one_sub {z₁ z₂ : ℝ} (hz₁ : 0 < z₁) (hz₂ : 0 < z₂)
    (s w : ℝ) :
    projectedCollisionIntegral z₁ z₂ s w =
      1 - (∫ z, halfSpaceDistF z₁ z₂ (s * z) ∂(gaussianReal 0 1)) / w := by
  have hint : Integrable (fun z => 1 - halfSpaceDistF z₁ z₂ (s * z) / w) (gaussianReal 0 1) :=
    (integrable_const 1).sub ((integrable_halfSpaceDistF_gaussianReal hz₁ hz₂ s).div_const w)
  rw [projectedCollisionIntegral,
    setIntegral_Ioi_halfNormalPDF_eq_gaussianReal
      (fun z => by rw [mul_neg, halfSpaceDistF_neg]) hint,
    integral_sub (integrable_const 1)
      ((integrable_halfSpaceDistF_gaussianReal hz₁ hz₂ s).div_const w),
    integral_const, integral_div]
  simp

/-- Lower bound on `∫_0^∞ f(z) F_{z₁, z₂}(s z) dz` by `alphaExact * F_{z₁, z₂}(s)`. -/
theorem alphaExact_mul_le_integral_halfSpaceDistF {z₁ z₂ s : ℝ} (hz₁ : 0 < z₁) (hz₂ : 0 < z₂) :
    alphaExact * halfSpaceDistF z₁ z₂ s ≤
      ∫ z, halfSpaceDistF z₁ z₂ (s * z) ∂(gaussianReal 0 1) := by
  rw [← setIntegral_halfSpaceDistF_eq_gaussianReal hz₁ hz₂ s]
  have hint_vol : IntegrableOn (fun z => halfNormalPDF z * halfSpaceDistF z₁ z₂ (s * z))
      (Ioi (0 : ℝ)) volume := by
    have h := integrable_halfSpaceDistF_gaussianReal hz₁ hz₂ s
    have h' := (integrable_withDensity_iff (measurable_gaussianPDF 0 1)
      (ae_of_all _ fun z => gaussianPDF_lt_top)).mp
      (by rwa [← gaussianReal_of_var_ne_zero 0 one_ne_zero])
    have h2 : Integrable (fun z => halfNormalPDF z * halfSpaceDistF z₁ z₂ (s * z)) volume := by
      convert h'.const_mul 2 using 1
      funext z
      simp only [halfNormalPDF_eq_two_mul_gaussianPDFReal, gaussianPDF,
        ENNReal.toReal_ofReal (gaussianPDFReal_nonneg 0 1 z)]
      ring
    exact h2.integrableOn
  have hsplit : ∫ z in Ioi (0 : ℝ), halfNormalPDF z * halfSpaceDistF z₁ z₂ (s * z) =
      (∫ z in Ioc (0 : ℝ) 1, halfNormalPDF z * halfSpaceDistF z₁ z₂ (s * z)) +
        (∫ z in Ioi (1 : ℝ), halfNormalPDF z * halfSpaceDistF z₁ z₂ (s * z)) := by
    rw [← setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
      (hint_vol.mono_set Ioc_subset_Ioi_self) (hint_vol.mono_set (Ioi_subset_Ioi zero_le_one)),
      Ioc_union_Ioi_eq_Ioi zero_le_one]
  have hpart1 : √(2 / Real.pi) * (1 - Real.exp (-(1 / 2 : ℝ))) * halfSpaceDistF z₁ z₂ s ≤
      ∫ z in Ioc (0 : ℝ) 1, halfNormalPDF z * halfSpaceDistF z₁ z₂ (s * z) := by
    have heval : ∫ z in Ioc (0 : ℝ) 1, halfNormalPDF z * (z * halfSpaceDistF z₁ z₂ s) =
        √(2 / Real.pi) * (1 - Real.exp (-(1 / 2 : ℝ))) * halfSpaceDistF z₁ z₂ s := by
      have hpull : ∫ z in Ioc (0 : ℝ) 1, halfNormalPDF z * (z * halfSpaceDistF z₁ z₂ s) =
          (∫ z in Ioc (0 : ℝ) 1, halfNormalPDF z * z) * halfSpaceDistF z₁ z₂ s := by
        rw [← integral_mul_const]
        refine setIntegral_congr_fun measurableSet_Ioc fun z _ => by ring
      rw [hpull, setIntegral_Ioc_halfNormalPDF_mul_id]
    rw [← heval]
    refine setIntegral_mono_on
      ((continuous_halfNormalPDF.mul (continuous_id.mul continuous_const)).integrableOn_Icc.mono_set
        Ioc_subset_Icc_self)
      (hint_vol.mono_set Ioc_subset_Ioi_self) measurableSet_Ioc fun z hz => ?_
    refine mul_le_mul_of_nonneg_left ?_ (halfNormalPDF_nonneg z)
    rw [mul_comm s z]
    exact mul_halfSpaceDistF_le hz₁ hz₂ hz.1 hz.2 s
  have hpart2 : (∫ z in Ioi (1 : ℝ), halfNormalPDF z) * halfSpaceDistF z₁ z₂ s ≤
      ∫ z in Ioi (1 : ℝ), halfNormalPDF z * halfSpaceDistF z₁ z₂ (s * z) := by
    rw [← integral_mul_const]
    refine setIntegral_mono_on (integrable_halfNormalPDF.integrableOn.mul_const _)
      (hint_vol.mono_set (Ioi_subset_Ioi zero_le_one)) measurableSet_Ioi fun z hz => ?_
    refine mul_le_mul_of_nonneg_left ?_ (halfNormalPDF_nonneg z)
    have h1 : |s| ≤ |s * z| := by
      rw [abs_mul, abs_of_pos (zero_lt_one.trans hz)]
      exact le_mul_of_one_le_right (abs_nonneg s) hz.le
    rw [← halfSpaceDistF_abs z₁ z₂ s, ← halfSpaceDistF_abs z₁ z₂ (s * z)]
    exact halfSpaceDistF_mono hz₁ hz₂ (abs_nonneg s) h1
  rw [hsplit, alphaExact, add_mul]
  linarith

/-- **Lemma `lem:UB` (`main.tex:638-655`, Eq. `eq:UB`)**:
For `z₁, z₂ > 0`, `s : ℝ`, and `w > 0`, the Section 4 integral collision probability satisfies
`p(r) ≤ 1 - alphaExact * (r / w) ≤ 1 - 0.63 * (r / w)`, where `r = F_{z₁, z₂}(s)`. -/
theorem projectedCollisionIntegral_le {z₁ z₂ w : ℝ} (hz₁ : 0 < z₁) (hz₂ : 0 < z₂)
    (hw : 0 < w) (s : ℝ) :
    projectedCollisionIntegral z₁ z₂ s w ≤ 1 - alphaExact * (halfSpaceDistF z₁ z₂ s / w) ∧
    projectedCollisionIntegral z₁ z₂ s w ≤ 1 - (63 / 100 : ℝ) * (halfSpaceDistF z₁ z₂ s / w) := by
  have h1 := alphaExact_mul_le_integral_halfSpaceDistF (s := s) hz₁ hz₂
  rw [projectedCollisionIntegral_eq_one_sub hz₁ hz₂ s w]
  have hbound1 : 1 - (∫ z, halfSpaceDistF z₁ z₂ (s * z) ∂(gaussianReal 0 1)) / w ≤
      1 - alphaExact * (halfSpaceDistF z₁ z₂ s / w) := by
    rw [← mul_div_assoc]
    linarith [div_le_div_of_nonneg_right h1 hw.le]
  have hα : (63 / 100 : ℝ) ≤ alphaExact := by linarith [alphaExact_gt]
  have hFnn : 0 ≤ halfSpaceDistF z₁ z₂ s / w := div_nonneg (halfSpaceDistF_nonneg hz₁ hz₂ s) hw.le
  exact ⟨hbound1, hbound1.trans (by nlinarith)⟩

/-- Upper bound `E[F_{z₁, z₂}(s Z)] ≤ F_{z₁, z₂}(s)` from concavity of `arcosh` and `E[Z²] = 1`
(`main.tex:672`). -/
theorem integral_halfSpaceDistF_le {z₁ z₂ : ℝ} (hz₁ : 0 < z₁) (hz₂ : 0 < z₂) (s : ℝ) :
    ∫ z, halfSpaceDistF z₁ z₂ (s * z) ∂(gaussianReal 0 1) ≤ halfSpaceDistF z₁ z₂ s := by
  obtain ⟨C, hC, hle⟩ := halfSpaceDistF_mul_le_tangent hz₁ hz₂ (s := s)
  have hsq_int : Integrable (fun z : ℝ => z ^ 2) (gaussianReal 0 1) := by
    simpa using (memLp_id_gaussianReal (μ := 0) (v := 1) 2).integrable_sq
  have hsq_val : ∫ z, z ^ 2 ∂(gaussianReal 0 1) = 1 := by
    have hv := variance_id_gaussianReal (μ := (0 : ℝ)) (v := 1)
    rw [variance_eq_integral measurable_id.aemeasurable] at hv
    simp only [id_eq] at hv
    rw [integral_id_gaussianReal] at hv
    simpa using hv
  have hterm_int : Integrable (fun z : ℝ => C * (z ^ 2 - 1)) (gaussianReal 0 1) :=
    (hsq_int.sub (integrable_const 1)).const_mul C
  have hdom : Integrable (fun z : ℝ => halfSpaceDistF z₁ z₂ s + C * (z ^ 2 - 1))
      (gaussianReal 0 1) :=
    (integrable_const _).add hterm_int
  have hmono := integral_mono (integrable_halfSpaceDistF_gaussianReal hz₁ hz₂ s) hdom hle
  rw [integral_add (integrable_const _) hterm_int, integral_const, integral_const_mul,
    integral_sub hsq_int (integrable_const 1), integral_const, hsq_val] at hmono
  simpa using hmono

/-- **Lemma `lem:LB` (`main.tex:658-675`, Eq. `eq:LB`)**:
For `z₁, z₂ > 0`, `s : ℝ`, and `w > 0`, the Section 4 integral collision probability satisfies
`1 - r / w ≤ p(r)`, where `r = F_{z₁, z₂}(s)`. -/
theorem le_projectedCollisionIntegral {z₁ z₂ w : ℝ} (hz₁ : 0 < z₁) (hz₂ : 0 < z₂)
    (hw : 0 < w) (s : ℝ) :
    1 - halfSpaceDistF z₁ z₂ s / w ≤ projectedCollisionIntegral z₁ z₂ s w := by
  rw [projectedCollisionIntegral_eq_one_sub hz₁ hz₂ s w]
  linarith [div_le_div_of_nonneg_right (integral_halfSpaceDistF_le hz₁ hz₂ s) hw.le]

/-! ### Two-Stage Gaussian-Projection + `ℍ²`-Geodesic LSH Family on `ℍ^d` -/

/-- Random projection of `p = (z, x) ∈ HyperbolicHalfSpace m` into `PoincareDisk2` along the
Gaussian vector `a ∈ ℝ^m`: `(z, x) ↦ (z, ⟨a, x⟩) ∈ ℍ² ≃ PoincareDisk2` (`main.tex:625`). -/
noncomputable def projectTo2D {m : ℕ} (a : EuclideanSpace ℝ (Fin m))
    (p : HyperbolicHalfSpace m) : PoincareDisk2 :=
  halfSpaceOneIsoPoincareDisk2 ⟨p.height, WithLp.toLp 2 (fun _ => ⟪a, p.horiz⟫), p.height_pos⟩

theorem dist_projectTo2D {m : ℕ} (a : EuclideanSpace ℝ (Fin m))
    (p q : HyperbolicHalfSpace m) :
    dist (projectTo2D a p) (projectTo2D a q) =
      halfSpaceDistF p.height q.height ⟪a, p.horiz - q.horiz⟫ := by
  rw [projectTo2D, projectTo2D, halfSpaceOneIsoPoincareDisk2.dist_eq,
    HyperbolicHalfSpace.dist_eq_F]
  have hnorm : ‖(WithLp.toLp 2 (fun _ : Fin 1 => ⟪a, p.horiz⟫) : EuclideanSpace ℝ (Fin 1)) -
      WithLp.toLp 2 (fun _ : Fin 1 => ⟪a, q.horiz⟫)‖ = |⟪a, p.horiz - q.horiz⟫| := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (abs_nonneg _), EuclideanSpace.real_norm_sq_eq]
    simp [inner_sub_right]
  rw [hnorm, halfSpaceDistF_abs]

/-- Product seed probability measure `stdGaussian ℝ^m × μ_R` for the Section 4 two-stage LSH
family on `HyperbolicHalfSpace m`. -/
noncomputable def gaussianGeodesicMeasure (m : ℕ) (R : ℝ) :
    Measure (EuclideanSpace ℝ (Fin m) × (ℝ × ℝ × ℝ)) :=
  (stdGaussian (EuclideanSpace ℝ (Fin m))).prod (kinematicProbMeasure R)

/-- The Section 4 two-stage hash function `h_{a, γ}(p) = h_γ(projectTo2D a p) ∈ Bool`
(`main.tex:625`). -/
noncomputable def gaussianGeodesicHash {m : ℕ}
    (seed : EuclideanSpace ℝ (Fin m) × (ℝ × ℝ × ℝ)) (p : HyperbolicHalfSpace m) : Bool :=
  geodesicHash seed.2 (projectTo2D seed.1 p)

theorem measurableSet_gaussianGeodesicHash_eq {m : ℕ} (p q : HyperbolicHalfSpace m) :
    MeasurableSet {seed : EuclideanSpace ℝ (Fin m) × (ℝ × ℝ × ℝ) |
      gaussianGeodesicHash seed p = gaussianGeodesicHash seed q} := by
  have hm (u : HyperbolicHalfSpace m) :
      Measurable (fun seed : EuclideanSpace ℝ (Fin m) × (ℝ × ℝ × ℝ) =>
        gaussianGeodesicHash seed u) := by
    have hcont_proj : Continuous (fun a : EuclideanSpace ℝ (Fin m) =>
        (poincareToHyperboloid (projectTo2D a u)).toVec) := by
      have hfun : (fun a : EuclideanSpace ℝ (Fin m) =>
          (poincareToHyperboloid (projectTo2D a u)).toVec) =
          fun a => ((⟪a, u.horiz⟫ ^ 2 + u.height ^ 2 + 1) / (2 * u.height),
            (⟪a, u.horiz⟫ ^ 2 + u.height ^ 2 - 1) / (2 * u.height),
            -⟪a, u.horiz⟫ / u.height) := by
        funext a
        obtain ⟨h0, h1, h2⟩ := poincareToHyperboloid_halfSpaceOne
          ⟨u.height, WithLp.toLp 2 (fun _ => ⟪a, u.horiz⟫), u.height_pos⟩
        rw [projectTo2D, Hyperboloid2.toVec_eq]
        exact Prod.ext h0 (Prod.ext h1 h2)
      rw [hfun]
      have hinner : Continuous (fun a : EuclideanSpace ℝ (Fin m) => ⟪a, u.horiz⟫) :=
        continuous_id.inner continuous_const
      fun_prop
    have hcont_val : Continuous (fun seed : EuclideanSpace ℝ (Fin m) × (ℝ × ℝ × ℝ) =>
        minkowskiInner (poincareToHyperboloid (projectTo2D seed.1 u)).toVec seed.2) :=
      continuous_minkowskiInner.comp ((hcont_proj.comp continuous_fst).prodMk continuous_snd)
    refine measurable_to_countable' fun b => ?_
    cases b
    · have hset : (fun seed => gaussianGeodesicHash seed u) ⁻¹' {false} =
          {seed | minkowskiInner (poincareToHyperboloid (projectTo2D seed.1 u)).toVec seed.2
            < 0} := by
        ext s; simp [gaussianGeodesicHash, geodesicHash_eq_decide]
      rw [hset]
      exact measurableSet_lt hcont_val.measurable measurable_const
    · have hset : (fun seed => gaussianGeodesicHash seed u) ⁻¹' {true} =
          {seed | 0 ≤ minkowskiInner
            (poincareToHyperboloid (projectTo2D seed.1 u)).toVec seed.2} := by
        ext s; simp [gaussianGeodesicHash, geodesicHash_eq_decide]
      rw [hset]
      exact measurableSet_le measurable_const hcont_val.measurable
  exact measurableSet_eq_fun (hm p) (hm q)

/-- Fubini representation of the two-stage collision probability on `HyperbolicHalfSpace m`. -/
theorem measureCollisionProb_gaussianGeodesicHash {m : ℕ} {R : ℝ} (hR : 0 < R)
    (p q : HyperbolicHalfSpace m) :
    Cslib.Probability.measureCollisionProb (gaussianGeodesicMeasure m R) gaussianGeodesicHash p q =
      ∫ a, Cslib.Probability.measureCollisionProb (kinematicProbMeasure R) geodesicHash
        (projectTo2D a p) (projectTo2D a q) ∂(stdGaussian (EuclideanSpace ℝ (Fin m))) := by
  have := isProbabilityMeasure_kinematicProbMeasure hR
  set E := {seed : EuclideanSpace ℝ (Fin m) × (ℝ × ℝ × ℝ) |
    gaussianGeodesicHash seed p = gaussianGeodesicHash seed q}
  have hE : MeasurableSet E := measurableSet_gaussianGeodesicHash_eq p q
  have hprod : (gaussianGeodesicMeasure m R) E =
      ∫⁻ a, kinematicProbMeasure R (Prod.mk a ⁻¹' E) ∂(stdGaussian (EuclideanSpace ℝ (Fin m))) :=
    Measure.prod_apply hE
  have hmeas_fun : Measurable (fun a : EuclideanSpace ℝ (Fin m) =>
      Cslib.Probability.measureCollisionProb (kinematicProbMeasure R) geodesicHash
        (projectTo2D a p) (projectTo2D a q)) := by
    have h1 := measurable_measure_prodMk_left (ν := kinematicProbMeasure R) hE
    exact ENNReal.measurable_toReal.comp h1
  have hint : Integrable (fun a : EuclideanSpace ℝ (Fin m) =>
      Cslib.Probability.measureCollisionProb (kinematicProbMeasure R) geodesicHash
        (projectTo2D a p) (projectTo2D a q)) (stdGaussian (EuclideanSpace ℝ (Fin m))) :=
    Integrable.of_mem_Icc 0 1 hmeas_fun.aemeasurable (ae_of_all _ fun a =>
      ⟨Cslib.Probability.measureCollisionProb_nonneg _ _ _ _,
        Cslib.Probability.measureCollisionProb_le_one _ _ _ _⟩)
  have hprod2 : (gaussianGeodesicMeasure m R) E =
      ∫⁻ a, ENNReal.ofReal (Cslib.Probability.measureCollisionProb (kinematicProbMeasure R)
        geodesicHash (projectTo2D a p) (projectTo2D a q))
        ∂(stdGaussian (EuclideanSpace ℝ (Fin m))) := by
    rw [hprod]
    refine lintegral_congr fun a => ?_
    rw [Cslib.Probability.measureCollisionProb, measureReal_def,
      ENNReal.ofReal_toReal (measure_ne_top _ _)]
    rfl
  rw [Cslib.Probability.measureCollisionProb, measureReal_def, hprod2,
    ← ofReal_integral_eq_lintegral_ofReal hint
      (ae_of_all _ fun a => Cslib.Probability.measureCollisionProb_nonneg _ _ _ _),
    ENNReal.toReal_ofReal (integral_nonneg fun a =>
      Cslib.Probability.measureCollisionProb_nonneg _ _ _ _)]

/-- Expectation of `F_{z₁, z₂}(⟪a, x₁ - x₂⟫)` under `a ∼ stdGaussian ℝ^m` equals the 1D standard
Gaussian expectation `E[F_{z₁, z₂}(‖x₁ - x₂‖ * Z)]` (2-stability of the Gaussian distribution,
`main.tex:628`). -/
theorem integral_dist_projectTo2D_eq_gaussianReal {m : ℕ} (p q : HyperbolicHalfSpace m) :
    ∫ a, dist (projectTo2D a p) (projectTo2D a q) ∂(stdGaussian (EuclideanSpace ℝ (Fin m))) =
      ∫ z, halfSpaceDistF p.height q.height (‖p.horiz - q.horiz‖ * z) ∂(gaussianReal 0 1) := by
  simp_rw [dist_projectTo2D]
  have hcont : Continuous (fun t : ℝ => halfSpaceDistF p.height q.height t) :=
    continuous_halfSpaceDistF_right p.height_pos q.height_pos
  have hcomm : (fun a : EuclideanSpace ℝ (Fin m) => ⟪a, p.horiz - q.horiz⟫) =
      (fun a : EuclideanSpace ℝ (Fin m) => ⟪p.horiz - q.horiz, a⟫) := by
    funext a; exact real_inner_comm _ _
  have hmap : (stdGaussian (EuclideanSpace ℝ (Fin m))).map (fun a => ⟪a, p.horiz - q.horiz⟫) =
      (gaussianReal 0 1).map (‖p.horiz - q.horiz‖ * ·) := by
    rw [hcomm, stdGaussian_map_inner, gaussianReal_map_const_mul, mul_zero, mul_one]
    congr 1
  calc ∫ a, halfSpaceDistF p.height q.height ⟪a, p.horiz - q.horiz⟫
          ∂(stdGaussian (EuclideanSpace ℝ (Fin m)))
      = ∫ t, halfSpaceDistF p.height q.height t
          ∂((stdGaussian (EuclideanSpace ℝ (Fin m))).map (fun a => ⟪a, p.horiz - q.horiz⟫)) := by
        rw [integral_map (by fun_prop) hcont.aestronglyMeasurable]
    _ = ∫ t, halfSpaceDistF p.height q.height t
          ∂((gaussianReal 0 1).map (‖p.horiz - q.horiz‖ * ·)) := by rw [hmap]
    _ = ∫ z, halfSpaceDistF p.height q.height (‖p.horiz - q.horiz‖ * z) ∂(gaussianReal 0 1) := by
        rw [integral_map (by fun_prop) hcont.aestronglyMeasurable]

/-- **Exact lower bound for the two-stage `ℍ^d` hash family (for ALL `p, q ∈ ℍ^{m+1}`)**:
`1 - dist p q / (π sinh R)` lower-bounds the collision probability of `gaussianGeodesicHash`. -/
theorem one_sub_dist_div_le_collisionProb_gaussianGeodesicHash {m : ℕ} {R : ℝ} (hR : 0 < R)
    (p q : HyperbolicHalfSpace m) :
    1 - dist p q / (Real.pi * Real.sinh R) ≤
      Cslib.Probability.measureCollisionProb (gaussianGeodesicMeasure m R)
        gaussianGeodesicHash p q := by
  have hsh : 0 < Real.sinh R := Real.sinh_pos_iff.mpr hR
  have hw : 0 < Real.pi * Real.sinh R := mul_pos Real.pi_pos hsh
  rw [measureCollisionProb_gaussianGeodesicHash hR p q]
  have hint_d : Integrable (fun a => dist (projectTo2D a p) (projectTo2D a q))
      (stdGaussian (EuclideanSpace ℝ (Fin m))) := by
    simp_rw [dist_projectTo2D]
    have hcont : Continuous (fun t : ℝ => halfSpaceDistF p.height q.height t) :=
      continuous_halfSpaceDistF_right p.height_pos q.height_pos
    have hcomm : (fun a : EuclideanSpace ℝ (Fin m) => ⟪a, p.horiz - q.horiz⟫) =
        (fun a : EuclideanSpace ℝ (Fin m) => ⟪p.horiz - q.horiz, a⟫) := by
      funext a; exact real_inner_comm _ _
    have hmap : (stdGaussian (EuclideanSpace ℝ (Fin m))).map (fun a => ⟪a, p.horiz - q.horiz⟫) =
        (gaussianReal 0 1).map (‖p.horiz - q.horiz‖ * ·) := by
      rw [hcomm, stdGaussian_map_inner, gaussianReal_map_const_mul, mul_zero, mul_one]
      congr 1
    have h1 : Integrable (fun t => halfSpaceDistF p.height q.height t)
        ((gaussianReal 0 1).map (‖p.horiz - q.horiz‖ * ·)) := by
      rw [integrable_map_measure hcont.aestronglyMeasurable (by fun_prop)]
      exact integrable_halfSpaceDistF_gaussianReal p.height_pos q.height_pos _
    rw [← hmap, integrable_map_measure hcont.aestronglyMeasurable (by fun_prop)] at h1
    exact h1
  have hint_lb : Integrable (fun a => 1 - dist (projectTo2D a p) (projectTo2D a q) /
      (Real.pi * Real.sinh R)) (stdGaussian (EuclideanSpace ℝ (Fin m))) :=
    (integrable_const 1).sub (hint_d.div_const _)
  have hint_cp : Integrable (fun a => Cslib.Probability.measureCollisionProb
      (kinematicProbMeasure R) geodesicHash (projectTo2D a p) (projectTo2D a q))
      (stdGaussian (EuclideanSpace ℝ (Fin m))) := by
    have := isProbabilityMeasure_kinematicProbMeasure hR
    have hE := measurableSet_gaussianGeodesicHash_eq p q
    have hm : Measurable (fun a => Cslib.Probability.measureCollisionProb
        (kinematicProbMeasure R) geodesicHash (projectTo2D a p) (projectTo2D a q)) :=
      ENNReal.measurable_toReal.comp
        (measurable_measure_prodMk_left (ν := kinematicProbMeasure R) hE)
    exact Integrable.of_mem_Icc 0 1 hm.aemeasurable (ae_of_all _ fun a =>
      ⟨Cslib.Probability.measureCollisionProb_nonneg _ _ _ _,
        Cslib.Probability.measureCollisionProb_le_one _ _ _ _⟩)
  have hmono : ∫ a, (1 - dist (projectTo2D a p) (projectTo2D a q) / (Real.pi * Real.sinh R))
      ∂(stdGaussian (EuclideanSpace ℝ (Fin m))) ≤
      ∫ a, Cslib.Probability.measureCollisionProb (kinematicProbMeasure R) geodesicHash
        (projectTo2D a p) (projectTo2D a q) ∂(stdGaussian (EuclideanSpace ℝ (Fin m))) :=
    integral_mono hint_lb hint_cp fun a => one_sub_dist_div_le_collisionProb_geodesicHash hR _ _
  rw [integral_sub (integrable_const 1) (hint_d.div_const _), integral_const, integral_div,
    integral_dist_projectTo2D_eq_gaussianReal] at hmono
  simp only [measureReal_def, measure_univ, ENNReal.toReal_one, one_smul] at hmono
  have hlb := integral_halfSpaceDistF_le p.height_pos q.height_pos ‖p.horiz - q.horiz‖
  rw [← HyperbolicHalfSpace.dist_eq_F p q] at hlb
  linarith [div_le_div_of_nonneg_right hlb hw.le]

/-- Auxiliary bound: `10000 ≤ cosh 10` (so shifting ball radius by `+ 10` absorbs a factor of
`100` on horizontal projections). -/
private lemma ten_thousand_le_cosh_ten : (10000 : ℝ) ≤ Real.cosh 10 := by
  have he : (2.7 : ℝ) ≤ Real.exp 1 := by
    have h := Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ 1 by norm_num) 5
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h
    norm_num at h
    linarith
  have he10 : (2.7 : ℝ) ^ 10 ≤ Real.exp 10 := by
    have hpow := pow_le_pow_left₀ (by norm_num) he 10
    rwa [← Real.exp_nat_mul, Nat.cast_ofNat, mul_one] at hpow
  rw [Real.cosh_eq]
  have hpos := Real.exp_pos (-10 : ℝ)
  norm_num at he10
  linarith

/-- If `p ∈ closedBall (basepoint m) R₀`, `|⟪a, p.horiz⟫| ≤ 100 * ‖p.horiz‖`, and `R₀ + 10 ≤ R`,
then `projectTo2D a p ∈ closedBall PoincareDisk2.origin R`. -/
private lemma projectTo2D_mem_closedBall {m : ℕ} {R₀ R : ℝ} (hR₀ : 0 ≤ R₀) (hR : R₀ + 10 ≤ R)
    {p : HyperbolicHalfSpace m} (hp : p ∈ closedBall (HyperbolicHalfSpace.basepoint m) R₀)
    {a : EuclideanSpace ℝ (Fin m)} (ha : |⟪a, p.horiz⟫| ≤ 100 * ‖p.horiz‖) :
    projectTo2D a p ∈ closedBall PoincareDisk2.origin R := by
  rw [mem_closedBall, projectTo2D, ← halfSpaceOneIsoPoincareDisk2_basepoint,
    halfSpaceOneIsoPoincareDisk2.dist_eq]
  have hR_nn : 0 ≤ R := by linarith
  rw [← Real.cosh_strictMonoOn.le_iff_le dist_nonneg hR_nn, HyperbolicHalfSpace.cosh_dist]
  have hnorm : ‖(WithLp.toLp 2 (fun _ : Fin 1 => ⟪a, p.horiz⟫) : EuclideanSpace ℝ (Fin 1)) -
      (HyperbolicHalfSpace.basepoint 1).horiz‖ ^ 2 = ⟪a, p.horiz⟫ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]; simp [HyperbolicHalfSpace.horiz_basepoint]
  rw [hnorm]
  simp only [HyperbolicHalfSpace.height_basepoint, mul_one]
  have hsq : ⟪a, p.horiz⟫ ^ 2 ≤ 10000 * ‖p.horiz‖ ^ 2 := by
    have h1 : |⟪a, p.horiz⟫| ^ 2 ≤ (100 * ‖p.horiz‖) ^ 2 :=
      pow_le_pow_left₀ (abs_nonneg _) ha 2
    rw [sq_abs] at h1
    linarith [show (100 * ‖p.horiz‖) ^ 2 = 10000 * ‖p.horiz‖ ^ 2 by ring]
  have hp_cosh : 1 + (‖p.horiz‖ ^ 2 + (p.height - 1) ^ 2) / (2 * p.height) ≤ Real.cosh R₀ := by
    have hd : dist p (HyperbolicHalfSpace.basepoint m) ≤ R₀ := mem_closedBall.mp hp
    have hc := Real.cosh_strictMonoOn.monotoneOn dist_nonneg hR₀ hd
    rw [HyperbolicHalfSpace.cosh_dist] at hc
    simpa [HyperbolicHalfSpace.height_basepoint, HyperbolicHalfSpace.horiz_basepoint] using hc
  have hp_pos := p.height_pos
  have h1 : 1 + (⟪a, p.horiz⟫ ^ 2 + (p.height - 1) ^ 2) / (2 * p.height) ≤
      10000 * (1 + (‖p.horiz‖ ^ 2 + (p.height - 1) ^ 2) / (2 * p.height)) := by
    have hdiv : (⟪a, p.horiz⟫ ^ 2 + (p.height - 1) ^ 2) / (2 * p.height) ≤
        10000 * ((‖p.horiz‖ ^ 2 + (p.height - 1) ^ 2) / (2 * p.height)) := by
      rw [← mul_div_assoc]
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      nlinarith [sq_nonneg (p.height - 1)]
    linarith
  have h2 : 10000 * Real.cosh R₀ ≤ Real.cosh R := by
    have hadd : Real.cosh (R₀ + 10) = Real.cosh R₀ * Real.cosh 10 + Real.sinh R₀ * Real.sinh 10 :=
      Real.cosh_add R₀ 10
    have hsh : 0 ≤ Real.sinh R₀ * Real.sinh 10 :=
      mul_nonneg (Real.sinh_nonneg_iff.mpr hR₀) (Real.sinh_nonneg_iff.mpr (by norm_num))
    have hle : Real.cosh (R₀ + 10) ≤ Real.cosh R :=
      Real.cosh_strictMonoOn.monotoneOn (show 0 ≤ R₀ + 10 by linarith) hR_nn hR
    nlinarith [ten_thousand_le_cosh_ten, Real.cosh_pos R₀]
  linarith

/-- **Upper bound for the two-stage `ℍ^d` hash family on `closedBall (basepoint m) R₀`**:
When `R ≥ R₀ + 10`, the collision probability of any `p, q ∈ closedBall (basepoint m) R₀` is at most
`1 - (63 / 100) * (dist p q / (π sinh R))`. -/
theorem collisionProb_gaussianGeodesicHash_le {m : ℕ} {R₀ R : ℝ} (hR₀ : 0 ≤ R₀)
    (hR_ge : R₀ + 10 ≤ R) {p q : HyperbolicHalfSpace m}
    (hp : p ∈ closedBall (HyperbolicHalfSpace.basepoint m) R₀)
    (hq : q ∈ closedBall (HyperbolicHalfSpace.basepoint m) R₀) :
    Cslib.Probability.measureCollisionProb (gaussianGeodesicMeasure m R)
      gaussianGeodesicHash p q ≤ 1 - (63 / 100 : ℝ) * (dist p q / (Real.pi * Real.sinh R)) := by
  have hR : 0 < R := by linarith
  have hsh : 0 < Real.sinh R := Real.sinh_pos_iff.mpr hR
  have hw : 0 < Real.pi * Real.sinh R := mul_pos Real.pi_pos hsh
  rw [measureCollisionProb_gaussianGeodesicHash hR p q]
  set μ := stdGaussian (EuclideanSpace ℝ (Fin m))
  set B₁ : Set (EuclideanSpace ℝ (Fin m)) := {a | 100 * ‖p.horiz‖ < |⟪a, p.horiz⟫|}
  set B₂ : Set (EuclideanSpace ℝ (Fin m)) := {a | 100 * ‖q.horiz‖ < |⟪a, q.horiz⟫|}
  set B := B₁ ∪ B₂
  have hB₁_meas : MeasurableSet B₁ :=
    measurableSet_lt measurable_const
      (continuous_abs.comp (continuous_id.inner continuous_const)).measurable
  have hB₂_meas : MeasurableSet B₂ :=
    measurableSet_lt measurable_const
      (continuous_abs.comp (continuous_id.inner continuous_const)).measurable
  have hB_meas : MeasurableSet B := hB₁_meas.union hB₂_meas
  have hB_bound (u : EuclideanSpace ℝ (Fin m)) :
      μ {a | 100 * ‖u‖ < |⟪a, u⟫|} ≤ ENNReal.ofReal (1 / 10000) := by
    by_cases hu : u = 0
    · subst hu
      have hemp : {a : EuclideanSpace ℝ (Fin m) |
          100 * ‖(0 : EuclideanSpace ℝ (Fin m))‖ < |⟪a, 0⟫|} = ∅ := by
        ext a; simp
      rw [hemp, measure_empty]; exact zero_le
    · have hpos : 0 < 100 * ‖u‖ := mul_pos (by norm_num) (norm_pos_iff.mpr hu)
      have hsub : {a : EuclideanSpace ℝ (Fin m) | 100 * ‖u‖ < |⟪a, u⟫|} ⊆
          {a | 100 * ‖u‖ ≤ |⟪u, a⟫|} := fun a ha => by
        simp only [Set.mem_ofPred_eq] at ha ⊢
        rw [real_inner_comm]
        exact ha.le
      refine (measure_mono hsub).trans ((stdGaussian_le_abs_inner_le u hpos).trans ?_)
      apply ENNReal.ofReal_le_ofReal
      have hne : ‖u‖ ≠ 0 := norm_ne_zero_iff.mpr hu
      have : ‖u‖ ^ 2 / (100 * ‖u‖) ^ 2 = 1 / 10000 := by field_simp; norm_num
      linarith
  have hB_real : μ.real B ≤ 2 / 10000 := by
    rw [measureReal_def]
    refine ENNReal.toReal_le_of_le_ofReal (by norm_num) ((measure_union_le B₁ B₂).trans ?_)
    refine (add_le_add (hB_bound p.horiz) (hB_bound q.horiz)).trans ?_
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num
  -- Define `g(a) = min (|⟪a, p.horiz - q.horiz⟫| / s) 1` (or `1` if `p.horiz = q.horiz`)
  set s := ‖p.horiz - q.horiz‖
  set d := dist p q
  set g : EuclideanSpace ℝ (Fin m) → ℝ := fun a =>
    if s = 0 then 1 else min (|⟪a, p.horiz - q.horiz⟫| / s) 1
  have hg_le1 (a : EuclideanSpace ℝ (Fin m)) : g a ≤ 1 := by
    dsimp only [g]
    split_ifs
    · exact le_rfl
    · exact min_le_right _ _
  have hg_nn (a : EuclideanSpace ℝ (Fin m)) : 0 ≤ g a := by
    dsimp only [g]
    split_ifs
    · exact zero_le_one
    · exact le_min (by positivity) zero_le_one
  -- Pointwise upper bound: `cp(a) ≤ 1 - (d / w) * (g a - B.indicator 1 a)`
  have hpt (a : EuclideanSpace ℝ (Fin m)) :
      Cslib.Probability.measureCollisionProb (kinematicProbMeasure R) geodesicHash
        (projectTo2D a p) (projectTo2D a q) ≤
      1 - (d / (Real.pi * Real.sinh R)) * (g a - B.indicator (fun _ => (1 : ℝ)) a) := by
    have := isProbabilityMeasure_kinematicProbMeasure hR
    by_cases haB : a ∈ B
    · rw [Set.indicator_of_mem haB]
      have hcp1 : Cslib.Probability.measureCollisionProb (kinematicProbMeasure R) geodesicHash
          (projectTo2D a p) (projectTo2D a q) ≤ 1 :=
        Cslib.Probability.measureCollisionProb_le_one _ _ _ _
      have hneg : (d / (Real.pi * Real.sinh R)) * (g a - 1) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (div_nonneg dist_nonneg hw.le) (by linarith [hg_le1 a])
      linarith
    · rw [Set.indicator_of_notMem haB, sub_zero]
      have ha1 : |⟪a, p.horiz⟫| ≤ 100 * ‖p.horiz‖ := by
        have : a ∉ B₁ := fun h => haB (Or.inl h)
        exact not_lt.mp this
      have ha2 : |⟪a, q.horiz⟫| ≤ 100 * ‖q.horiz‖ := by
        have : a ∉ B₂ := fun h => haB (Or.inr h)
        exact not_lt.mp this
      have hp' := projectTo2D_mem_closedBall hR₀ hR_ge hp ha1
      have hq' := projectTo2D_mem_closedBall hR₀ hR_ge hq ha2
      rw [collisionProb_geodesicHash hR hp' hq', dist_projectTo2D]
      have hd_le : d * g a ≤ halfSpaceDistF p.height q.height ⟪a, p.horiz - q.horiz⟫ := by
        rw [show d = halfSpaceDistF p.height q.height s from HyperbolicHalfSpace.dist_eq_F p q]
        dsimp only [g]
        split_ifs with hs0
        · rw [mul_one, hs0]
          have heq : p.horiz = q.horiz := sub_eq_zero.mp (norm_eq_zero.mp hs0)
          simp [heq]
        · have hs_pos : 0 < s := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hs0)
          set z := |⟪a, p.horiz - q.horiz⟫| / s
          have hz_nn : 0 ≤ z := div_nonneg (abs_nonneg _) hs_pos.le
          have harg : |⟪a, p.horiz - q.horiz⟫| = z * s := by
            dsimp only [z]; exact (div_mul_cancel₀ _ hs_pos.ne').symm
          rw [← halfSpaceDistF_abs p.height q.height ⟪a, p.horiz - q.horiz⟫, harg]
          rcases le_total z 1 with hz1 | hz1
          · rw [min_eq_left hz1]
            rcases hz_nn.eq_or_lt with hz0 | hz0
            · rw [← hz0, mul_zero]; exact halfSpaceDistF_nonneg p.height_pos q.height_pos _
            · rw [mul_comm]
              exact mul_halfSpaceDistF_le p.height_pos q.height_pos hz0 hz1 s
          · rw [min_eq_right hz1, mul_one]
            exact halfSpaceDistF_mono p.height_pos q.height_pos hs_pos.le
              (le_mul_of_one_le_left hs_pos.le hz1)
      have hdiv : d / (Real.pi * Real.sinh R) * g a ≤
          halfSpaceDistF p.height q.height ⟪a, p.horiz - q.horiz⟫ / (Real.pi * Real.sinh R) := by
        rw [div_mul_eq_mul_div]
        exact div_le_div_of_nonneg_right hd_le hw.le
      linarith
  -- Compute `∫ a, g a ∂μ ≥ alphaExact`
  have hg_int : Integrable g μ := by
    have hm : Measurable g := by
      dsimp only [g]
      split_ifs
      · exact measurable_const
      · exact (((continuous_abs.comp
          (continuous_id.inner continuous_const)).div_const s).measurable).min measurable_const
    exact Integrable.of_mem_Icc 0 1 hm.aemeasurable (ae_of_all _ fun a => ⟨hg_nn a, hg_le1 a⟩)
  have hg_ge : alphaExact ≤ ∫ a, g a ∂μ := by
    by_cases hs0 : s = 0
    · have h1 : ∫ a, g a ∂μ = 1 := by
        simp [g, hs0]
      rw [h1]
      have hle1 : alphaExact ≤ 1 := by
        have h1' : ∫ z in Ioc (0 : ℝ) 1, halfNormalPDF z * z ≤
            ∫ z in Ioc (0 : ℝ) 1, halfNormalPDF z := by
          refine setIntegral_mono_on
            ((continuous_halfNormalPDF.mul continuous_id).integrableOn_Icc.mono_set
              Ioc_subset_Icc_self)
            (continuous_halfNormalPDF.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
            measurableSet_Ioc fun z hz => mul_le_of_le_one_right (halfNormalPDF_nonneg z) hz.2
        have hsplit : ∫ z in Ioi (0 : ℝ), halfNormalPDF z =
            (∫ z in Ioc (0 : ℝ) 1, halfNormalPDF z) + (∫ z in Ioi (1 : ℝ), halfNormalPDF z) := by
          rw [← setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
            integrable_halfNormalPDF.integrableOn integrable_halfNormalPDF.integrableOn,
            Ioc_union_Ioi_eq_Ioi zero_le_one]
        rw [setIntegral_Ioi_halfNormalPDF] at hsplit
        rw [setIntegral_Ioc_halfNormalPDF_mul_id] at h1'
        unfold alphaExact
        linarith
      exact hle1
    · have hs_pos : 0 < s := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hs0)
      have hcomm : (fun a : EuclideanSpace ℝ (Fin m) => ⟪a, p.horiz - q.horiz⟫) =
          (fun a : EuclideanSpace ℝ (Fin m) => ⟪p.horiz - q.horiz, a⟫) := by
        funext a; exact real_inner_comm _ _
      have hmap : μ.map (fun a => ⟪a, p.horiz - q.horiz⟫) = (gaussianReal 0 1).map (s * ·) := by
        dsimp only [μ, s]
        rw [hcomm, stdGaussian_map_inner, gaussianReal_map_const_mul, mul_zero, mul_one]
        congr 1
      have hcont : Continuous (fun t : ℝ => min (|t| / s) 1) := by fun_prop
      have heq_g : ∫ a, g a ∂μ = ∫ z, min |z| 1 ∂(gaussianReal 0 1) := by
        have h1 : ∫ a, g a ∂μ = ∫ a, min (|⟪a, p.horiz - q.horiz⟫| / s) 1 ∂μ := by
          simp only [g, hs0, ↓reduceIte]
        rw [h1, ← integral_map (by fun_prop) hcont.aestronglyMeasurable, hmap,
          integral_map (by fun_prop) hcont.aestronglyMeasurable]
        refine integral_congr_ae (ae_of_all _ fun z => ?_)
        dsimp only
        rw [abs_mul, abs_of_pos hs_pos, mul_div_cancel_left₀ _ hs_pos.ne']
      rw [heq_g]
      have hint_min : Integrable (fun z : ℝ => min |z| 1) (gaussianReal 0 1) :=
        Integrable.of_mem_Icc 0 1 (by fun_prop : Continuous fun z : ℝ => min |z| 1).aemeasurable
          (ae_of_all _ fun z => ⟨le_min (abs_nonneg z) zero_le_one, min_le_right _ _⟩)
      rw [← setIntegral_Ioi_halfNormalPDF_eq_gaussianReal (fun z => by simp) hint_min]
      have hvol : Integrable (fun z => halfNormalPDF z * min |z| 1) volume := by
        have h' := (integrable_withDensity_iff (measurable_gaussianPDF 0 1)
          (ae_of_all _ fun z => gaussianPDF_lt_top)).mp
          (by rwa [← gaussianReal_of_var_ne_zero 0 one_ne_zero])
        convert h'.const_mul 2 using 1
        funext z
        simp only [halfNormalPDF_eq_two_mul_gaussianPDFReal, gaussianPDF,
          ENNReal.toReal_ofReal (gaussianPDFReal_nonneg 0 1 z)]
        ring
      have hsplit : ∫ z in Ioi (0 : ℝ), halfNormalPDF z * min |z| 1 =
          (∫ z in Ioc (0 : ℝ) 1, halfNormalPDF z * min |z| 1) +
            (∫ z in Ioi (1 : ℝ), halfNormalPDF z * min |z| 1) := by
        rw [← setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
          hvol.integrableOn hvol.integrableOn, Ioc_union_Ioi_eq_Ioi zero_le_one]
      have hIoc : ∫ z in Ioc (0 : ℝ) 1, halfNormalPDF z * min |z| 1 =
          √(2 / Real.pi) * (1 - Real.exp (-(1 / 2 : ℝ))) := by
        have hcongr : ∫ z in Ioc (0 : ℝ) 1, halfNormalPDF z * min |z| 1 =
            ∫ z in Ioc (0 : ℝ) 1, halfNormalPDF z * z := by
          refine setIntegral_congr_fun measurableSet_Ioc fun z hz => ?_
          rw [abs_of_pos hz.1, min_eq_left hz.2]
        rw [hcongr, setIntegral_Ioc_halfNormalPDF_mul_id]
      have hIoi : ∫ z in Ioi (1 : ℝ), halfNormalPDF z * min |z| 1 =
          ∫ z in Ioi (1 : ℝ), halfNormalPDF z := by
        refine setIntegral_congr_fun measurableSet_Ioi fun z hz => ?_
        rw [abs_of_pos (zero_lt_one.trans hz), min_eq_right hz.le, mul_one]
      rw [hsplit, hIoc, hIoi, alphaExact]
  -- Integrate the pointwise bound over `μ`
  have hint_cp : Integrable (fun a => Cslib.Probability.measureCollisionProb
      (kinematicProbMeasure R) geodesicHash (projectTo2D a p) (projectTo2D a q)) μ := by
    have := isProbabilityMeasure_kinematicProbMeasure hR
    have hE := measurableSet_gaussianGeodesicHash_eq p q
    have hm : Measurable (fun a => Cslib.Probability.measureCollisionProb
        (kinematicProbMeasure R) geodesicHash (projectTo2D a p) (projectTo2D a q)) :=
      ENNReal.measurable_toReal.comp
        (measurable_measure_prodMk_left (ν := kinematicProbMeasure R) hE)
    exact Integrable.of_mem_Icc 0 1 hm.aemeasurable (ae_of_all _ fun a =>
      ⟨Cslib.Probability.measureCollisionProb_nonneg _ _ _ _,
        Cslib.Probability.measureCollisionProb_le_one _ _ _ _⟩)
  have hint_ind : Integrable (B.indicator (fun _ => (1 : ℝ))) μ :=
    (integrable_const (1 : ℝ)).indicator hB_meas
  have hint_sub : Integrable
      (fun a => (d / (Real.pi * Real.sinh R)) * (g a - B.indicator (fun _ => (1 : ℝ)) a)) μ :=
    (hg_int.sub hint_ind).const_mul _
  have hint_rhs : Integrable
      (fun a => 1 - (d / (Real.pi * Real.sinh R)) * (g a - B.indicator (fun _ => (1 : ℝ)) a)) μ :=
    (integrable_const 1).sub hint_sub
  have hmono := integral_mono hint_cp hint_rhs hpt
  rw [integral_sub (integrable_const 1) hint_sub,
    integral_const, integral_const_mul, integral_sub hg_int hint_ind,
    integral_indicator_const (1 : ℝ) hB_meas, smul_eq_mul, mul_one] at hmono
  simp only [measureReal_def, measure_univ, ENNReal.toReal_one, smul_eq_mul, mul_one] at hmono
  have hdiff : (63 / 100 : ℝ) ≤ (∫ a, g a ∂μ) - (μ B).toReal := by
    rw [measureReal_def] at hB_real
    linarith [alphaExact_gt, hg_ge, hB_real]
  have hd_nn : 0 ≤ d / (Real.pi * Real.sinh R) := div_nonneg dist_nonneg hw.le
  nlinarith

/-! ### Theorem `thm:lsh-ub-general-d` (`main.tex:380-383`) & Small-`c` Analysis -/

/-- **Theorem `thm:lsh-ub-general-d` (Section 4 Gaussian-projection + `ℍ²`-geodesic scheme,
`main.tex:380-383` & `680-684`)**:
For `d ≥ 3` (`m = d - 1`), any bounded ball `closedBall (basepoint m) R₀ ⊆ ℍ^d`, distance
threshold `r > 0`, and approximation factor `c ≥ 1.59` (indeed any `c > 1 / 0.63`), the Section 4
Gaussian-projection + `ℍ²`-geodesic-partition LSH family on `closedBall (basepoint m) R₀` is
`(r, c * r, p₁, p₂)`-sensitive with `0 < p₂ < p₁ < 1` and `ρ(p₁, p₂) ≤ 1.59 / c`. -/
theorem lsh_ub_general_d_gaussian {d : ℕ} {R₀ r c : ℝ} (hR₀ : 0 ≤ R₀) (hr : 0 < r)
    (hc : (159 : ℝ) / 100 ≤ c) :
    let R := max (R₀ + 10) (c * r)
    let p₁ := 1 - r / (Real.pi * Real.sinh R)
    let p₂ := 1 - (63 / 100 : ℝ) * c * r / (Real.pi * Real.sinh R)
    IsMetricLSH (gaussianGeodesicMeasure (d - 1) R)
      (fun seed (p : closedBall (HyperbolicHalfSpace.basepoint (d - 1)) R₀) =>
        gaussianGeodesicHash seed p.1) r c p₁ p₂ ∧
    lshRho p₁ p₂ ≤ (159 / 100 : ℝ) / c := by
  set R := max (R₀ + 10) (c * r)
  have hR_ge : R₀ + 10 ≤ R := le_max_left _ _
  have hR_cr : c * r ≤ R := le_max_right _ _
  have hR_pos : 0 < R := by linarith
  have hc1 : 1 < c := by linarith
  have hsh_pos : 0 < Real.sinh R := Real.sinh_pos_iff.mpr hR_pos
  have hw_pos : 0 < Real.pi * Real.sinh R := mul_pos Real.pi_pos hsh_pos
  have hR_le_sinh : R ≤ Real.sinh R := Real.self_le_sinh_iff.mpr hR_pos.le
  have hcr_lt : (63 / 100 : ℝ) * c * r < Real.pi * Real.sinh R := by
    have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
    nlinarith
  set p₁ := 1 - r / (Real.pi * Real.sinh R)
  set p₂ := 1 - (63 / 100 : ℝ) * c * r / (Real.pi * Real.sinh R)
  have hαc : 1 < (63 / 100 : ℝ) * c := by nlinarith
  have hp₂_pos : 0 < p₂ := sub_pos.mpr ((div_lt_one hw_pos).mpr hcr_lt)
  have hp₂_lt_p₁ : p₂ < p₁ := by
    dsimp only [p₁, p₂]
    have hlt : r < (63 / 100 : ℝ) * c * r := by nlinarith
    linarith [div_lt_div_of_pos_right hlt hw_pos]
  have hp₁_lt_one : p₁ < 1 := by
    dsimp only [p₁]; linarith [div_pos hr hw_pos]
  have : IsProbabilityMeasure (kinematicProbMeasure R) :=
    isProbabilityMeasure_kinematicProbMeasure hR_pos
  refine ⟨{
    isProb := by unfold gaussianGeodesicMeasure; infer_instance
    countable_codomain := inferInstance
    measurable_collision := fun p q => measurableSet_gaussianGeodesicHash_eq p.1 q.1
    r_pos := hr
    one_lt_c := hc1
    p₂_pos := hp₂_pos
    p₂_lt_p₁ := hp₂_lt_p₁
    p₁_lt_one := hp₁_lt_one
    sensitive := {
      le_of_near := fun p q hnear => by
        have h1 := one_sub_dist_div_le_collisionProb_gaussianGeodesicHash hR_pos p.1 q.1
        have hd : dist p.1 q.1 ≤ r := hnear
        have hdiv : dist p.1 q.1 / (Real.pi * Real.sinh R) ≤ r / (Real.pi * Real.sinh R) :=
          div_le_div_of_nonneg_right hd hw_pos.le
        change p₁ ≤ Cslib.Probability.measureCollisionProb (gaussianGeodesicMeasure (d - 1) R)
          gaussianGeodesicHash p.1 q.1
        dsimp only [p₁]
        linarith
      le_of_far := fun p q hfar => by
        have h1 := collisionProb_gaussianGeodesicHash_le hR₀ hR_ge p.2 q.2
        have hd : c * r ≤ dist p.1 q.1 := hfar
        have hdiv : c * r / (Real.pi * Real.sinh R) ≤ dist p.1 q.1 / (Real.pi * Real.sinh R) :=
          div_le_div_of_nonneg_right hd hw_pos.le
        change Cslib.Probability.measureCollisionProb (gaussianGeodesicMeasure (d - 1) R)
          gaussianGeodesicHash p.1 q.1 ≤ p₂
        dsimp only [p₂]
        rw [mul_assoc, mul_div_assoc]
        linarith
    }
  }, ?_⟩
  have hrho := Cslib.DataStructure.NearNeighbor.rho_one_sub_le (div_pos hr hw_pos) hαc
    (by rw [← mul_div_assoc]; exact (div_lt_one hw_pos).mpr hcr_lt)
  have h159 : 1 / ((63 / 100 : ℝ) * c) ≤ (159 / 100 : ℝ) / c := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  calc lshRho p₁ p₂
      = Cslib.DataStructure.NearNeighbor.rho (1 - r / (Real.pi * Real.sinh R))
          (1 - (63 / 100 : ℝ) * c * (r / (Real.pi * Real.sinh R))) := by
        change Cslib.DataStructure.NearNeighbor.rho p₁ p₂ = _
        simp only [p₁, p₂, mul_div_assoc, mul_assoc]
    _ ≤ 1 / ((63 / 100 : ℝ) * c) := hrho
    _ ≤ (159 / 100 : ℝ) / c := h159

/-- Sharpness witness for Section 4 (`main.tex:681`, `main.tex:773`): for `c = 11 / 10`
(`1 < c < √(π / 2)`), the Section 4 integral collision probability `projectedCollisionIntegral`
assigns a strictly higher collision probability to a horizontal pair at distance `c * r`
(with `r = 1 / 10`) than to a vertical pair at distance `r`. Thus the Section 4 Gaussian-projection
scheme genuinely requires `c ≥ 1 / α` to guarantee `p₁ > p₂`. -/
theorem section4_gaussian_small_c_counterexample :
    ∃ r w s : ℝ, 0 < r ∧ 0 < w ∧ 0 < s ∧
      halfSpaceDistF 1 (Real.exp r) 0 = r ∧
      halfSpaceDistF 1 1 s = (11 / 10 : ℝ) * r ∧
      projectedCollisionIntegral 1 (Real.exp r) 0 w < projectedCollisionIntegral 1 1 s w := by
  set r : ℝ := 1 / 10
  set w : ℝ := 10
  set cr : ℝ := (11 / 10 : ℝ) * r
  set s : ℝ := 2 * Real.sinh (cr / 2)
  have hr : 0 < r := by norm_num [r]
  have hw : 0 < w := by norm_num [w]
  have hcr : 0 < cr := by norm_num [cr, r]
  have hs : 0 < s := mul_pos two_pos (Real.sinh_pos_iff.mpr (half_pos hcr))
  refine ⟨r, w, s, hr, hw, hs, ?_, ?_, ?_⟩
  · rw [halfSpaceDistF_eq_arcosh]
    have hcosh : 1 + (0 ^ 2 + (1 - Real.exp r) ^ 2) / (2 * 1 * Real.exp r) = Real.cosh r := by
      rw [Real.cosh_eq, Real.exp_neg]
      have he : Real.exp r ≠ 0 := (Real.exp_pos r).ne'
      field_simp; ring
    rw [hcosh, Real.arcosh_cosh hr.le]
  · rw [halfSpaceDistF_eq_arcosh]
    have hcosh : 1 + (s ^ 2 + (1 - 1) ^ 2) / (2 * 1 * 1) = Real.cosh cr := by
      dsimp only [s]
      have h := Real.cosh_two_mul (cr / 2)
      rw [show 2 * (cr / 2) = cr by ring] at h
      have hcs := Real.cosh_sq_sub_sinh_sq (cr / 2)
      linarith
    rw [hcosh, Real.arcosh_cosh hcr.le]
  · rw [projectedCollisionIntegral_eq_one_sub one_pos (Real.exp_pos r) 0 w,
      projectedCollisionIntegral_eq_one_sub one_pos one_pos s w]
    have hvert : ∫ z, halfSpaceDistF 1 (Real.exp r) (0 * z) ∂(gaussianReal 0 1) = r := by
      have hconst : ∀ z : ℝ, halfSpaceDistF 1 (Real.exp r) (0 * z) = r := fun z => by
        rw [zero_mul, halfSpaceDistF_eq_arcosh]
        have hcosh : 1 + (0 ^ 2 + (1 - Real.exp r) ^ 2) / (2 * 1 * Real.exp r) = Real.cosh r := by
          rw [Real.cosh_eq, Real.exp_neg]
          have he : Real.exp r ≠ 0 := (Real.exp_pos r).ne'
          field_simp; ring
        rw [hcosh, Real.arcosh_cosh hr.le]
      simp_rw [hconst]
      simp
    have hpt : ∀ z : ℝ, halfSpaceDistF 1 1 (s * z) ≤ s * |z| := fun z => by
      have hle : Real.cosh (halfSpaceDistF 1 1 (s * z)) ≤ Real.cosh (s * |z|) := by
        rw [cosh_halfSpaceDistF one_pos one_pos (s * z)]
        have hquad : 1 + (s * |z|) ^ 2 / 2 ≤ Real.cosh (s * |z|) := by
          have hcosh_ge (t : ℝ) (ht : 0 ≤ t) : 1 + t ^ 2 / 2 ≤ Real.cosh t := by
            have hm : MonotoneOn (fun x : ℝ => Real.cosh x - (1 + x ^ 2 / 2)) (Ici 0) := by
              apply monotoneOn_of_deriv_nonneg (convex_Ici 0) (by fun_prop) (by fun_prop)
              intro x hx
              have hd : HasDerivAt (fun y : ℝ => Real.cosh y - (1 + y ^ 2 / 2))
                  (Real.sinh x - x) x := by
                refine ((Real.hasDerivAt_cosh x).sub ((hasDerivAt_const x (1 : ℝ)).add
                  ((hasDerivAt_pow 2 x).div_const 2))).congr_deriv ?_
                ring
              rw [hd.deriv]
              linarith [Real.self_le_sinh_iff.mpr (interior_subset hx)]
            have h0 := hm (le_refl 0) ht ht
            simp at h0
            linarith
          exact hcosh_ge (s * |z|) (mul_nonneg hs.le (abs_nonneg z))
        have h1 : 1 + ((s * z) ^ 2 + (1 - 1) ^ 2) / (2 * 1 * 1) = 1 + (s * |z|) ^ 2 / 2 := by
          have habs : (s * |z|) ^ 2 = s ^ 2 * z ^ 2 := by rw [mul_pow, sq_abs]
          rw [habs]; ring
        linarith
      exact (Real.cosh_strictMonoOn.le_iff_le (halfSpaceDistF_nonneg one_pos one_pos _)
        (mul_nonneg hs.le (abs_nonneg z))).mp hle
    have hint_abs : Integrable (fun z : ℝ => |z|) (gaussianReal 0 1) :=
      (memLp_id_gaussianReal (μ := 0) (v := 1) 1).integrable le_rfl |>.norm
    have hEabs : ∫ z, |z| ∂(gaussianReal 0 1) = √(2 / Real.pi) := by
      rw [← setIntegral_Ioi_halfNormalPDF_eq_gaussianReal (fun z => abs_neg z) hint_abs]
      have hcongr : ∫ z in Ioi (0 : ℝ), halfNormalPDF z * |z| =
          ∫ z in Ioi (0 : ℝ), halfNormalPDF z * z :=
        setIntegral_congr_fun measurableSet_Ioi fun z hz => by rw [abs_of_pos hz]
      rw [hcongr]
      have htend : Filter.Tendsto (fun t : ℝ => -√(2 / Real.pi) * Real.exp (-(t ^ 2) / 2))
          Filter.atTop (nhds 0) := by
        have h1 : Filter.Tendsto (fun t : ℝ => -(t ^ 2) / 2) Filter.atTop Filter.atBot := by
          have hsq : Filter.Tendsto (fun t : ℝ => t ^ 2 / 2) Filter.atTop Filter.atTop :=
            (Filter.tendsto_pow_atTop (by norm_num : 2 ≠ 0)).atTop_div_const two_pos
          have hneg := Filter.tendsto_neg_atTop_atBot.comp hsq
          simpa [Function.comp_def, neg_div] using hneg
        simpa using (Real.tendsto_exp_atBot.comp h1).const_mul (-√(2 / Real.pi))
      have hint_z : IntegrableOn (fun z => halfNormalPDF z * z) (Ioi (0 : ℝ)) volume := by
        have h' := (integrable_withDensity_iff (measurable_gaussianPDF 0 1)
          (ae_of_all _ fun z => gaussianPDF_lt_top)).mp
          (by rwa [← gaussianReal_of_var_ne_zero 0 one_ne_zero] :
            Integrable (fun z => |z|) (volume.withDensity (gaussianPDF 0 1)))
        have h2 : Integrable (fun z => halfNormalPDF z * |z|) volume := by
          convert h'.const_mul 2 using 1
          funext z
          simp only [halfNormalPDF_eq_two_mul_gaussianPDFReal, gaussianPDF,
            ENNReal.toReal_ofReal (gaussianPDFReal_nonneg 0 1 z)]
          ring
        exact h2.integrableOn.congr_fun
          (fun z hz => by dsimp only; rw [abs_of_pos hz]) measurableSet_Ioi
      have hftc := integral_Ioi_of_hasDerivAt_of_tendsto'
        (fun x _ => hasDerivAt_halfNormal_antideriv x) hint_z htend
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, neg_zero, zero_div,
        Real.exp_zero, mul_one, sub_neg_eq_add, zero_add] at hftc
      exact hftc
    have hhoriz : ∫ z, halfSpaceDistF 1 1 (s * z) ∂(gaussianReal 0 1) ≤ s * √(2 / Real.pi) := by
      calc ∫ z, halfSpaceDistF 1 1 (s * z) ∂(gaussianReal 0 1)
          ≤ ∫ z, s * |z| ∂(gaussianReal 0 1) :=
            integral_mono (integrable_halfSpaceDistF_gaussianReal one_pos one_pos s)
              (hint_abs.const_mul s) hpt
        _ = s * √(2 / Real.pi) := by rw [integral_const_mul, hEabs]
    -- Show `s * √(2 / π) < r`: `s < 0.111`, `√(2/π) < 0.8`, `0.111 * 0.8 = 0.0888 < 0.1`
    have hs_lt : s < (111 : ℝ) / 1000 := by
      have hsh := Real.sinh_le_mul_exp_sq_div_six (show (0 : ℝ) ≤ cr / 2 by positivity)
      have hexp : Real.exp ((cr / 2) ^ 2 / 6) ≤ (1001 : ℝ) / 1000 := by
        have h1 : (cr / 2) ^ 2 / 6 ≤ (1 : ℝ) / 1500 := by norm_num [cr, r]
        have h2 := Real.exp_bound' (show (0 : ℝ) ≤ (cr / 2) ^ 2 / 6 by positivity)
          (by linarith : (cr / 2) ^ 2 / 6 ≤ 1) (n := 2) (by norm_num)
        simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h2
        norm_num [cr, r] at h2 ⊢
        linarith
      dsimp only [s]
      norm_num [cr, r] at hsh hexp ⊢
      nlinarith
    have hsqrt_lt : √(2 / Real.pi) < (8 : ℝ) / 10 := by
      rw [Real.sqrt_lt' (by norm_num), div_lt_iff₀ Real.pi_pos]
      linarith [Real.pi_gt_d4]
    rw [hvert]
    have hlt : ∫ z, halfSpaceDistF 1 1 (s * z) ∂(gaussianReal 0 1) < r := by
      have : s * √(2 / Real.pi) < (111 : ℝ) / 1000 * ((8 : ℝ) / 10) :=
        mul_lt_mul'' hs_lt hsqrt_lt hs.le (Real.sqrt_nonneg _)
      dsimp only [r]
      linarith
    linarith [div_lt_div_of_pos_right hlt hw]

/-! ### Midpoint-Net Companion for `1 < c < 1.59` & Full `thm:lsh-ub-general-d` -/

/-- Compact midpoint-net LSH family on `closedBall (basepoint m) R₀`: achieves `0 < p₂ < p₁ < 1`
(hence `ρ(p₁, p₂) < 1`) for EVERY `c > 1` and `r > 0`. Used to cover the `1 < c < 1.59` regime
of Theorem `thm:lsh-ub-general-d` where `1.59 / c > 1`. -/
private theorem exists_lsh_midpoint_net {m : ℕ} {R₀ r c : ℝ} (hR₀ : 0 ≤ R₀) (hr : 0 < r)
    (hc : 1 < c) :
    ∃ (ι : Type) (_ : MeasurableSpace ι) (seed : Measure ι) (Y : Type)
      (hash : ι → closedBall (HyperbolicHalfSpace.basepoint m) R₀ → Y) (p₁ p₂ : ℝ),
      IsMetricLSH seed hash r c p₁ p₂ ∧ lshRho p₁ p₂ < 1 := by
  classical
  set B := closedBall (HyperbolicHalfSpace.basepoint m) R₀
  have hcomp : IsCompact B := isCompact_closedBall_basepoint R₀
  set ε := (c - 1) * r / 8
  have hε : 0 < ε := by positivity
  -- Cover `B` by finitely many open balls of radius `ε` centered in `B`
  have htb : TotallyBounded B := hcomp.totallyBounded
  obtain ⟨S, hSB, hSfin, hScov⟩ := Metric.finite_approx_of_totallyBounded htb ε hε
  have hSne : S.Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    have h0 : HyperbolicHalfSpace.basepoint m ∈ B := mem_closedBall_self hR₀
    have := hScov h0
    simp [hemp] at this
  -- Pad with at least 2 indices so `N ≥ 2` and `p₁ < 1`
  let finS : Finset (HyperbolicHalfSpace m) := hSfin.toFinset
  have hfinS_pos : 0 < finS.card := Finset.card_pos.mpr (by simpa [finS] using hSne)
  let N : ℕ := max finS.card 2
  have hN2 : 2 ≤ N := le_max_right _ _
  have hNpos : 0 < N := by omega
  let listS : List (HyperbolicHalfSpace m) := finS.toList
  have hlen : listS.length = finS.card := Finset.length_toList finS
  let net : Fin N → HyperbolicHalfSpace m := fun i =>
    if h : i.1 < listS.length then listS[i.1]'h else HyperbolicHalfSpace.basepoint m
  have hnet_cov (x : HyperbolicHalfSpace m) (hx : x ∈ B) :
      ∃ i : Fin N, dist x (net i) < ε := by
    have hmem := hScov hx
    simp only [Set.mem_iUnion, exists_prop] at hmem
    obtain ⟨y, hyS, hxy⟩ := hmem
    have hy_list : y ∈ listS := Finset.mem_toList.mpr (hSfin.mem_toFinset.mpr hyS)
    obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hy_list
    have hidxN : idx < N := lt_of_lt_of_le (hlen ▸ hidx) (le_max_left _ _)
    refine ⟨⟨idx, hidxN⟩, ?_⟩
    simpa [net, hidx, mem_ball] using hxy
  let φ : B → Fin N := fun x => (hnet_cov x.1 x.2).choose
  have hφ (x : B) : dist x.1 (net (φ x)) < ε := (hnet_cov x.1 x.2).choose_spec
  -- Seed space `Option (Fin N)`: `none` has weight `1/4`, `some i` has weight `3 / (4 N)`
  let _ : MeasurableSpace (Option (Fin N)) := ⊤
  let seedPMF : PMF (Option (Fin N)) :=
    PMF.ofFintype (fun s => match s with
      | none => (1 / 4 : ℝ≥0∞)
      | some _ => (3 : ℝ≥0∞) / (4 * (N : ℝ≥0∞))) (by
      rw [Fintype.sum_option, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hNne : (N : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr hNpos.ne'
      have hNtop : (N : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top N
      have hprod : (N : ℝ≥0∞) * (3 / (4 * (N : ℝ≥0∞))) = 3 / 4 := by
        rw [mul_div_assoc', mul_comm (4 : ℝ≥0∞) (N : ℝ≥0∞),
          ENNReal.mul_div_mul_left _ _ hNne hNtop]
      rw [hprod, ← ENNReal.add_div, show (1 : ℝ≥0∞) + 3 = 4 by norm_num,
        ENNReal.div_self (by norm_num) (by norm_num)])
  let hash : Option (Fin N) → B → Option (Fin N) × Bool := fun s x =>
    match s with
    | none => (none, false)
    | some i =>
      if dist x.1 (net i) ≤ r / 2 + ε then (some i, true) else (some (φ x), false)
  let p₁ : ℝ := 1 / 4 + 3 / (4 * (N : ℝ))
  let p₂ : ℝ := 1 / 4
  have hNreal : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN2
  have hp₂_pos : 0 < p₂ := by norm_num [p₂]
  have hp₂_lt_p₁ : p₂ < p₁ := by
    dsimp only [p₁, p₂]
    have : 0 < 3 / (4 * (N : ℝ)) := by positivity
    linarith
  have hp₁_lt_one : p₁ < 1 := by
    dsimp only [p₁]
    have : 3 / (4 * (N : ℝ)) ≤ 3 / 8 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    linarith
  refine ⟨Option (Fin N), ⊤, seedPMF.toMeasure, Option (Fin N) × Bool, hash, p₁, p₂, {
    isProb := PMF.toMeasure.isProbabilityMeasure seedPMF
    countable_codomain := inferInstance
    measurable_collision := fun _ _ => trivial
    r_pos := hr
    one_lt_c := hc
    p₂_pos := hp₂_pos
    p₂_lt_p₁ := hp₂_lt_p₁
    p₁_lt_one := hp₁_lt_one
    sensitive := {
      le_of_near := fun x y hnear => by
        obtain ⟨mid, hmidB, hpm, hmq⟩ := exists_midpoint_closedBall hR₀ x.2 y.2
        obtain ⟨i₀, hi₀⟩ := hnet_cov mid hmidB
        have hxi : dist x.1 (net i₀) ≤ r / 2 + ε := by
          have := dist_triangle x.1 mid (net i₀)
          have hd : dist x.1 y.1 ≤ r := hnear
          linarith
        have hyi : dist y.1 (net i₀) ≤ r / 2 + ε := by
          have := dist_triangle y.1 mid (net i₀)
          rw [dist_comm y.1 mid] at this
          have hd : dist x.1 y.1 ≤ r := hnear
          linarith
        have hsub : ({none, some i₀} : Set (Option (Fin N))) ⊆
            {s | hash s x = hash s y} := by
          rintro s (rfl | rfl)
          · rfl
          · simp [hash, hxi, hyi]
        rw [Cslib.Probability.measureCollisionProb, measureReal_def]
        have hmeas : ENNReal.ofReal p₁ ≤ seedPMF.toMeasure {s | hash s x = hash s y} := by
          refine le_trans ?_ (measure_mono hsub)
          rw [PMF.toMeasure_apply_eq_toOuterMeasure_apply _ MeasurableSet.of_discrete,
            PMF.toOuterMeasure_apply]
          have hpair : ∑' s : Option (Fin N),
              ({none, some i₀} : Set (Option (Fin N))).indicator seedPMF s =
              seedPMF none + seedPMF (some i₀) := by
            rw [tsum_eq_sum (s := ({none, some i₀} : Finset (Option (Fin N))))]
            · rw [Finset.sum_pair (by simp)]
              simp [Set.indicator]
            · intro s hs
              simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hs
              simp [Set.indicator, hs.1, hs.2]
          rw [hpair]
          have hval : seedPMF none + seedPMF (some i₀) = ENNReal.ofReal p₁ := by
            simp only [seedPMF, PMF.ofFintype_apply, p₁]
            rw [ENNReal.ofReal_add (by norm_num) (by positivity),
              ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_div_of_pos (by positivity),
              ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_one, ENNReal.ofReal_natCast]
            simp only [ENNReal.ofReal_ofNat]
          rw [hval]
        exact (ENNReal.toReal_ofReal (by positivity)).symm.trans_le
          (ENNReal.toReal_mono (measure_ne_top _ _) hmeas)
      le_of_far := fun x y hfar => by
        have hsub : {s : Option (Fin N) | hash s x = hash s y} ⊆ {none} := by
          intro s hs
          cases s with
          | none => rfl
          | some i =>
            exfalso
            simp only [Set.mem_ofPred_eq, hash] at hs
            have hcr : c * r ≤ dist x.1 y.1 := hfar
            split_ifs at hs with h1 h2 h2
            · have htri := dist_triangle x.1 (net i) y.1
              rw [dist_comm (net i) y.1] at htri
              dsimp only [ε] at h1 h2
              nlinarith
            · simp at hs
            · simp at hs
            · have hφeq : φ x = φ y := by simpa using hs
              have htri := dist_triangle x.1 (net (φ x)) y.1
              rw [hφeq, dist_comm (net (φ y)) y.1] at htri
              have hxε := hφ x
              have hyε := hφ y
              rw [hφeq] at hxε
              dsimp only [ε] at hxε hyε
              nlinarith
        rw [Cslib.Probability.measureCollisionProb, measureReal_def]
        have hmeas : seedPMF.toMeasure {s | hash s x = hash s y} ≤ ENNReal.ofReal p₂ := by
          refine (measure_mono hsub).trans ?_
          rw [PMF.toMeasure_apply_singleton _ _ MeasurableSet.of_discrete]
          simp only [seedPMF, PMF.ofFintype_apply, p₂,
            ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 4),
            ENNReal.ofReal_one, ENNReal.ofReal_ofNat, le_rfl]
        exact ENNReal.toReal_le_of_le_ofReal (by positivity) hmeas
    }
  }, Cslib.DataStructure.NearNeighbor.rho_lt_one hp₂_pos hp₂_lt_p₁ hp₁_lt_one.le⟩

/-- **Theorem `thm:lsh-ub-general-d` (`main.tex:380-383`)**:
For any `d : ℕ` (in particular `d ≥ 3`), bounded hyperbolic ball
`closedBall (basepoint (d - 1)) R₀ ⊆ ℍ^d` (`R₀ ≥ 0`), `r > 0`, and `c > 1`, there exists an
`(r, c * r, p₁, p₂)`-sensitive LSH family on `closedBall (basepoint (d - 1)) R₀` with
`0 < p₂ < p₁ < 1` and `ρ(p₁, p₂) ≤ 1.59 / c`. Uses the Section 4 Gaussian-projection +
`ℍ²`-geodesic scheme (`lsh_ub_general_d_gaussian`) for `c ≥ 1.59`, and the midpoint-net family for
`1 < c < 1.59` (where `1.59 / c > 1`). -/
theorem lsh_ub_general_d {d : ℕ} {R₀ r c : ℝ} (hR₀ : 0 ≤ R₀)
    (hr : 0 < r) (hc : 1 < c) :
    ∃ (ι : Type) (_ : MeasurableSpace ι) (seed : Measure ι) (Y : Type)
      (hash : ι → closedBall (HyperbolicHalfSpace.basepoint (d - 1)) R₀ → Y) (p₁ p₂ : ℝ),
      IsMetricLSH seed hash r c p₁ p₂ ∧ lshRho p₁ p₂ ≤ (159 / 100 : ℝ) / c := by
  by_cases hc159 : (159 : ℝ) / 100 ≤ c
  · obtain ⟨hlsh, hrho⟩ := lsh_ub_general_d_gaussian (d := d) hR₀ hr hc159
    exact ⟨_, inferInstance, _, Bool, _, _, _, hlsh, hrho⟩
  · push Not at hc159
    obtain ⟨ι, mι, seed, Y, hash, p₁, p₂, hlsh, hrho⟩ :=
      exists_lsh_midpoint_net (m := d - 1) hR₀ hr hc
    have hge1 : 1 ≤ (159 / 100 : ℝ) / c :=
      (one_le_div (one_pos.trans hc)).mpr hc159.le
    exact ⟨ι, mι, seed, Y, hash, p₁, p₂, hlsh, hrho.le.trans hge1⟩

/-- Finite-point-set version of **Theorem `thm:lsh-ub-general-d` (`main.tex:380-383`,
Section 4 `main.tex:625`)**: for any `d : ℕ` (in particular `d ≥ 3`), finite point set
`P : Finset (HyperbolicHalfSpace (d - 1))`, `r > 0`, and `c > 1`, choosing `R₀` large enough
so `P ⊆ closedBall (basepoint (d - 1)) R₀` yields an `(r, c * r, p₁, p₂)`-sensitive LSH family
on `{p : HyperbolicHalfSpace (d - 1) // p ∈ P}` with `0 < p₂ < p₁ < 1` and `ρ(p₁, p₂) ≤ 1.59 / c`.
-/
theorem lsh_ub_general_d_finset {d : ℕ} (P : Finset (HyperbolicHalfSpace (d - 1)))
    {r c : ℝ} (hr : 0 < r) (hc : 1 < c) :
    ∃ (ι : Type) (_ : MeasurableSpace ι) (seed : Measure ι) (Y : Type)
      (hash : ι → {p : HyperbolicHalfSpace (d - 1) // p ∈ P} → Y) (p₁ p₂ : ℝ),
      IsMetricLSH seed hash r c p₁ p₂ ∧ lshRho p₁ p₂ ≤ (159 / 100 : ℝ) / c := by
  set R₀ : ℝ := P.sum (fun p => dist p (HyperbolicHalfSpace.basepoint (d - 1)))
  have hR₀ : 0 ≤ R₀ := Finset.sum_nonneg fun _ _ => dist_nonneg
  have hmem (p : HyperbolicHalfSpace (d - 1)) (hp : p ∈ P) :
      p ∈ closedBall (HyperbolicHalfSpace.basepoint (d - 1)) R₀ :=
    mem_closedBall.mpr
      (Finset.single_le_sum (fun q _ => dist_nonneg (x := q)) hp)
  obtain ⟨ι, mι, seed, Y, hash, p₁, p₂, hlsh, hrho⟩ := lsh_ub_general_d (d := d) hR₀ hr hc
  let hash' : ι → {p : HyperbolicHalfSpace (d - 1) // p ∈ P} → Y :=
    fun i p => hash i ⟨p.1, hmem p.1 p.2⟩
  refine ⟨ι, mι, seed, Y, hash', p₁, p₂, {
    isProb := hlsh.isProb
    countable_codomain := hlsh.countable_codomain
    measurable_collision := fun x y =>
      hlsh.measurable_collision ⟨x.1, hmem x.1 x.2⟩ ⟨y.1, hmem y.1 y.2⟩
    r_pos := hlsh.r_pos
    one_lt_c := hlsh.one_lt_c
    p₂_pos := hlsh.p₂_pos
    p₂_lt_p₁ := hlsh.p₂_lt_p₁
    p₁_lt_one := hlsh.p₁_lt_one
    sensitive := {
      le_of_near := fun x y hnear =>
        hlsh.sensitive.le_of_near ⟨x.1, hmem x.1 x.2⟩ ⟨y.1, hmem y.1 y.2⟩ hnear
      le_of_far := fun x y hfar =>
        hlsh.sensitive.le_of_far ⟨x.1, hmem x.1 x.2⟩ ⟨y.1, hmem y.1 y.2⟩ hfar
    }
  }, hrho⟩

attribute [nolint defsWithUnderscore]
  halfNormalPDF alphaExact projectedCollisionIntegral projectTo2D
  gaussianGeodesicMeasure gaussianGeodesicHash

end Papers.arxiv_2603_19724
