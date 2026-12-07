module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dmytro Ivanchenko, Rostyslav Yamnenko,
   "Dunnett's and Tukey's procedures under mixed model covariance structures: dimensional
   reduction of multivariate-t integrals", arXiv:2610.26115v1, https://arxiv.org/abs/2610.26115v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_26115.Defs
public import Mathlib.Probability.Independence.Basic
import TauCeti.Probability.Distributions.Gaussian.Cdf
import TauCeti.Probability.Distributions.ChiSquared.Basic
import Papers.arxiv_2610_26115.ConditionalReduction
import Papers.arxiv_2610_26115.RangeAndBounds
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Probability.Density

/-!
# Dunnett--Sobel Product Inequalities (`arXiv:2610.26115`, Section 1.1)

Formalizes the general `p ≥ 2` Dunnett--Sobel bivariate product inequalities (`eq:10`, `eq:11`) and
marginal product bounds (`eq:8`, lines 208–237 of `dunnett_arxiv_19.10.2026.tex`):

* `dunnettReducedOneSided_ge_bivariate_rpow` and `dunnettReducedTwoSided_ge_bivariate_rpow`:
  `(P_2) ^ (p / 2) ≤ P_p` for all `p ≥ 2`, `ρ ∈ [0, 1)`, and `ν > 0` (`d'' ≥ 0` in the two-sided
  case), proved by Jensen's inequality for `t ↦ t ^ (p / 2)` on `[0, ∞)`.
* `dunnettReducedOneSided_ge_marginal_pow` and `dunnettReducedTwoSided_ge_marginal_pow`:
  `(P_1) ^ p ≤ P_p` for all `p : ℕ` (`eq:8` and two-sided companion).
* `prob_dunnettOneSided_ge_bivariate_rpow`, `prob_dunnettTwoSided_ge_bivariate_rpow`,
  `prob_dunnettOneSided_ge_marginal_pow`, and `prob_dunnettTwoSided_ge_marginal_pow`:
  probabilistic Dunnett--Sobel bounds comparing the `p`-variate joint probability against the
  `(p / 2)`-th power of the bivariate probability (`eq:10`, `eq:11`) and the `p`-th power of the
  marginal probability (`eq:8`).
* `dunnettReducedOneSided_one_lt_bivariate_sqrt`: sharp `p = 1` counterexample at `ρ = 1/2`,
  `d' = 0` showing `P_1 = 1/2 < (1/3)^(1/2) = (P_2)^(1/2)` (confirming that `p = 1` is an equality
  for the marginal bound `eq:8`, whereas `p = 2` is the equality case of `eq:10` and `eq:11`).
-/

open MeasureTheory ProbabilityTheory Real Set

namespace Papers.arxiv_2610_26115

public section

private lemma integrableOn_chiSqScalePDF_Ioi_of_pos {ν : ℝ} (hν : 0 < ν) :
    IntegrableOn (chiSqScalePDF ν) (Ioi (0 : ℝ)) := by
  have hconst : IntegrableOn (fun w : ℝ ↦ (ν ^ (ν / 2) / (2 ^ (ν / 2 - 1) *
      Real.Gamma (ν / 2))) * (w ^ (ν - 1) * Real.exp (-(ν / 2) * w ^ 2))) (Ioi (0 : ℝ)) :=
    (integrableOn_rpow_mul_exp_neg_mul_sq (half_pos hν) (by linarith)).const_mul _
  refine hconst.congr_fun (fun w hw ↦ ?_) measurableSet_Ioi
  rw [chiSqScalePDF_of_pos hw]; dsimp only
  rw [show -(ν / 2) * w ^ 2 = -ν * w ^ 2 / 2 by ring, mul_assoc]

private lemma integral_chiSqScalePDF_eq_one_of_pos {ν : ℝ} (hν : 0 < ν) :
    ∫ w in Ioi (0 : ℝ), chiSqScalePDF ν w = 1 := by
  have heq : EqOn (chiSqScalePDF ν) (fun w : ℝ ↦ (ν ^ (ν / 2) / (2 ^ (ν / 2 - 1) *
      Real.Gamma (ν / 2))) * (w ^ (ν - 1) * Real.exp (-(ν / 2) * w ^ (2 : ℝ)))) (Ioi (0 : ℝ)) :=
    fun w hw ↦ by
      rw [chiSqScalePDF_of_pos hw]; dsimp only
      rw [Real.rpow_two, show -(ν / 2) * w ^ 2 = -ν * w ^ 2 / 2 by ring]; ring
  rw [setIntegral_congr_fun measurableSet_Ioi heq, integral_const_mul,
    integral_rpow_mul_exp_neg_mul_rpow zero_lt_two (by linarith : -1 < ν - 1) (half_pos hν),
    show ((ν - 1) + 1) / 2 = ν / 2 by ring, show -((ν - 1) + 1) / 2 = -(ν / 2) by ring,
    Real.div_rpow hν.le (by norm_num : (0 : ℝ) ≤ 2)]
  have h1 : (2 : ℝ) ^ (ν / 2 - 1) * (2 : ℝ) ^ (1 : ℝ) = (2 : ℝ) ^ (ν / 2) := by
    rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]; congr 1; ring
  rw [Real.rpow_one] at h1
  have hnu : ν ^ (ν / 2) * ν ^ (-(ν / 2)) = 1 := by
    rw [← Real.rpow_add hν, add_neg_cancel, Real.rpow_zero]
  have h2 : (2 : ℝ) ^ (ν / 2 - 1) * 2 * (2 : ℝ) ^ (-(ν / 2)) = 1 := by
    rw [h1, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2), add_neg_cancel, Real.rpow_zero]
  have hG : Real.Gamma (ν / 2) ≠ 0 := (Real.Gamma_pos_of_pos (half_pos hν)).ne'
  calc
    ν ^ (ν / 2) / (2 ^ (ν / 2 - 1) * Real.Gamma (ν / 2)) *
        (ν ^ (-(ν / 2)) / (2 : ℝ) ^ (-(ν / 2)) * (1 / 2) * Real.Gamma (ν / 2)) =
        (ν ^ (ν / 2) * ν ^ (-(ν / 2))) * (Real.Gamma (ν / 2) / Real.Gamma (ν / 2)) /
          ((2 : ℝ) ^ (ν / 2 - 1) * 2 * (2 : ℝ) ^ (-(ν / 2))) := by ring
    _ = 1 := by rw [hnu, h2, div_self hG]; norm_num

private noncomputable def chiSqScaleMeasure (ν : ℝ) : Measure ℝ :=
  volume.withDensity fun w ↦ ENNReal.ofReal (Set.indicator (Ioi (0 : ℝ)) (chiSqScalePDF ν) w)

private lemma isProbabilityMeasure_chiSqScaleMeasure {ν : ℝ} (hν : 0 < ν) :
    IsProbabilityMeasure (chiSqScaleMeasure ν) := ⟨by
  have hind_nn : 0 ≤ᵐ[volume] Set.indicator (Ioi (0 : ℝ)) (chiSqScalePDF ν) :=
    Filter.Eventually.of_forall fun w ↦
      Set.indicator_nonneg (fun w _ ↦ chiSqScalePDF_nonneg hν.le w) w
  rw [chiSqScaleMeasure, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
    ← ofReal_integral_eq_lintegral_ofReal
      ((integrableOn_chiSqScalePDF_Ioi_of_pos hν).integrable_indicator measurableSet_Ioi)
      hind_nn,
    integral_indicator measurableSet_Ioi, integral_chiSqScalePDF_eq_one_of_pos hν,
    ENNReal.ofReal_one]⟩

private lemma integral_prod_chiSqScaleMeasure_eq {ν : ℝ} (hν : 0 < ν)
    (g : ℝ → ℝ → ℝ) (hg_meas : Measurable (Function.uncurry g))
    (hg_nn : ∀ w u, 0 < w → 0 ≤ g w u) (hg_le : ∀ w u, 0 < w → g w u ≤ 1) (n : ℕ) :
    ∫ q : ℝ × ℝ, (if 0 < q.1 then g q.1 q.2 else 0) ^ n
        ∂((chiSqScaleMeasure ν).prod (gaussianReal 0 1)) =
      ∫ w in Ioi (0 : ℝ), (∫ u : ℝ, (g w u) ^ n * stdNormalPDF u) * chiSqScalePDF ν w := by
  have : IsProbabilityMeasure (chiSqScaleMeasure ν) := isProbabilityMeasure_chiSqScaleMeasure hν
  let g' : ℝ × ℝ → ℝ := fun q ↦ (if 0 < q.1 then g q.1 q.2 else 0) ^ n
  have hg'_meas : Measurable g' :=
    (Measurable.ite (measurable_fst measurableSet_Ioi) hg_meas measurable_const).pow_const n
  have hg'_bound : ∀ q : ℝ × ℝ, ‖g' q‖ ≤ 1 := fun q ↦ by
    dsimp only [g']
    by_cases hq : 0 < q.1
    · simp only [hq, ↓reduceIte]
      rw [Real.norm_of_nonneg (pow_nonneg (hg_nn q.1 q.2 hq) n)]
      exact pow_le_one₀ (hg_nn q.1 q.2 hq) (hg_le q.1 q.2 hq)
    · simp only [hq, ↓reduceIte, zero_pow_eq]; split_ifs <;> norm_num
  rw [integral_prod _ (Integrable.of_bound hg'_meas.aestronglyMeasurable 1
    (Filter.Eventually.of_forall hg'_bound))]
  have hind_nn : 0 ≤ᵐ[volume] Set.indicator (Ioi (0 : ℝ)) (chiSqScalePDF ν) :=
    Filter.Eventually.of_forall fun w ↦
      Set.indicator_nonneg (fun w _ ↦ chiSqScalePDF_nonneg hν.le w) w
  rw [chiSqScaleMeasure, TauCeti.Probability.integral_withDensity_ofReal
    ((measurable_chiSqScalePDF ν).indicator measurableSet_Ioi).aemeasurable hind_nn,
    ← integral_indicator measurableSet_Ioi]
  have hnorm : ∀ f : ℝ → ℝ, ∫ u : ℝ, f u ∂(gaussianReal 0 1) = ∫ u : ℝ, f u * stdNormalPDF u := by
    intro f
    rw [gaussianReal_of_var_ne_zero 0 one_ne_zero, gaussianPDF_def,
      TauCeti.Probability.integral_withDensity_ofReal
        (measurable_gaussianPDFReal 0 1).aemeasurable
        (Filter.Eventually.of_forall (gaussianPDFReal_nonneg 0 1))]
    congr 1 with u; rw [smul_eq_mul, mul_comm, ← stdNormalPDF_def]
  congr 1 with w
  by_cases hw : 0 < w
  · simp [g', hw, smul_eq_mul, mul_comm, hnorm]
  · simp [hw]

private lemma dunnett_jensen_rpow_half {ν : ℝ} (hν : 0 < ν) {p : ℕ} (hp : 2 ≤ p)
    (g : ℝ → ℝ → ℝ) (hg_meas : Measurable (Function.uncurry g))
    (hg_nn : ∀ w u, 0 < w → 0 ≤ g w u) (hg_le : ∀ w u, 0 < w → g w u ≤ 1) :
    (∫ w in Ioi (0 : ℝ), (∫ u : ℝ, (g w u) ^ 2 * stdNormalPDF u) * chiSqScalePDF ν w) ^
        ((p : ℝ) / 2) ≤
      ∫ w in Ioi (0 : ℝ), (∫ u : ℝ, (g w u) ^ p * stdNormalPDF u) * chiSqScalePDF ν w := by
  have : IsProbabilityMeasure (chiSqScaleMeasure ν) := isProbabilityMeasure_chiSqScaleMeasure hν
  let μ : Measure (ℝ × ℝ) := (chiSqScaleMeasure ν).prod (gaussianReal 0 1)
  let g' : ℝ × ℝ → ℝ := fun q ↦ if 0 < q.1 then g q.1 q.2 else 0
  have hg'_meas : Measurable g' :=
    Measurable.ite (measurable_fst measurableSet_Ioi) hg_meas measurable_const
  have hg'_nn : ∀ q, 0 ≤ g' q := fun q ↦ by
    by_cases hq : 0 < q.1 <;> simp [g', hq, hg_nn]
  have hg'_le : ∀ q, g' q ≤ 1 := fun q ↦ by
    by_cases hq : 0 < q.1 <;> simp [g', hq, hg_le]
  let f : ℝ × ℝ → ℝ := fun q ↦ (g' q) ^ 2
  have hf_meas : Measurable f := hg'_meas.pow_const 2
  have hf_nn : ∀ q, 0 ≤ f q := fun q ↦ sq_nonneg _
  have hf_le : ∀ q, f q ≤ 1 := fun q ↦ pow_le_one₀ (hg'_nn q) (hg'_le q)
  have hr : (1 : ℝ) ≤ (p : ℝ) / 2 := by
    have : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
    linarith
  have hj := (convexOn_rpow hr).map_integral_le (μ := μ)
    (continuous_id.rpow_const (fun _ ↦ Or.inr (by linarith))).continuousOn
    isClosed_Ici (Filter.Eventually.of_forall hf_nn)
    (Integrable.of_bound hf_meas.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun q ↦ by
      rw [Real.norm_of_nonneg (hf_nn q)]; exact hf_le q))
    (Integrable.of_bound ((hf_meas.pow_const ((p : ℝ) / 2)).aestronglyMeasurable) 1
      (Filter.Eventually.of_forall fun q ↦ by
        dsimp only [Function.comp]
        rw [Real.norm_of_nonneg (Real.rpow_nonneg (hf_nn q) _)]
        exact Real.rpow_le_one (hf_nn q) (hf_le q) (by linarith)))
  have hp_eq : (fun q : ℝ × ℝ ↦ (f q) ^ ((p : ℝ) / 2)) = fun q ↦ (g' q) ^ p := by
    ext q
    calc ((g' q) ^ (2 : ℕ)) ^ ((p : ℝ) / 2)
        = ((g' q) ^ (2 : ℝ)) ^ ((p : ℝ) / 2) := by rw [← Real.rpow_natCast]; norm_num
      _ = (g' q) ^ ((2 : ℝ) * ((p : ℝ) / 2)) := by rw [← Real.rpow_mul (hg'_nn q)]
      _ = (g' q) ^ (p : ℝ) := by congr 1; ring
      _ = (g' q) ^ p := Real.rpow_natCast _ p
  calc
    (∫ w in Ioi (0 : ℝ), (∫ u : ℝ, (g w u) ^ 2 * stdNormalPDF u) * chiSqScalePDF ν w) ^
        ((p : ℝ) / 2)
        = (∫ q, f q ∂μ) ^ ((p : ℝ) / 2) := by
          rw [integral_prod_chiSqScaleMeasure_eq hν g hg_meas hg_nn hg_le 2]
    _ ≤ ∫ q, (f q) ^ ((p : ℝ) / 2) ∂μ := hj
    _ = ∫ q, (g' q) ^ p ∂μ := by simp only [hp_eq]
    _ = ∫ w in Ioi (0 : ℝ), (∫ u : ℝ, (g w u) ^ p * stdNormalPDF u) * chiSqScalePDF ν w :=
        integral_prod_chiSqScaleMeasure_eq hν g hg_meas hg_nn hg_le p

private lemma dunnett_jensen_marginal_pow {ν : ℝ} (hν : 0 < ν) (p : ℕ)
    (g : ℝ → ℝ → ℝ) (hg_meas : Measurable (Function.uncurry g))
    (hg_nn : ∀ w u, 0 < w → 0 ≤ g w u) (hg_le : ∀ w u, 0 < w → g w u ≤ 1) :
    (∫ w in Ioi (0 : ℝ), (∫ u : ℝ, g w u * stdNormalPDF u) * chiSqScalePDF ν w) ^ p ≤
      ∫ w in Ioi (0 : ℝ), (∫ u : ℝ, (g w u) ^ p * stdNormalPDF u) * chiSqScalePDF ν w := by
  have : IsProbabilityMeasure (chiSqScaleMeasure ν) := isProbabilityMeasure_chiSqScaleMeasure hν
  let μ : Measure (ℝ × ℝ) := (chiSqScaleMeasure ν).prod (gaussianReal 0 1)
  let g' : ℝ × ℝ → ℝ := fun q ↦ if 0 < q.1 then g q.1 q.2 else 0
  have hg'_meas : Measurable g' :=
    Measurable.ite (measurable_fst measurableSet_Ioi) hg_meas measurable_const
  have hg'_nn : ∀ q, 0 ≤ g' q := fun q ↦ by
    by_cases hq : 0 < q.1 <;> simp [g', hq, hg_nn]
  have hg'_le : ∀ q, g' q ≤ 1 := fun q ↦ by
    by_cases hq : 0 < q.1 <;> simp [g', hq, hg_le]
  have hj := (convexOn_pow p).map_integral_le (μ := μ) (continuous_pow p).continuousOn
    isClosed_Ici (Filter.Eventually.of_forall hg'_nn)
    (Integrable.of_bound hg'_meas.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun q ↦ by
      rw [Real.norm_of_nonneg (hg'_nn q)]; exact hg'_le q))
    (Integrable.of_bound (hg'_meas.pow_const p).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun q ↦ by
        dsimp only [Function.comp]
        rw [Real.norm_of_nonneg (pow_nonneg (hg'_nn q) p)]
        exact pow_le_one₀ (hg'_nn q) (hg'_le q)))
  have h1 := integral_prod_chiSqScaleMeasure_eq hν g hg_meas hg_nn hg_le 1
  simp only [pow_one] at h1
  rw [← h1, ← integral_prod_chiSqScaleMeasure_eq hν g hg_meas hg_nn hg_le p]
  simpa [Function.comp, g'] using hj

/-- **Dunnett--Sobel one-sided product inequality (`eq:10`, general `p ≥ 2`)**:
For all `p ≥ 2`, `ρ ∈ [0, 1)`, `ν > 0`, and `d' : ℝ`,
`(dunnettReducedOneSided 2 ρ ν d') ^ (p / 2) ≤ dunnettReducedOneSided p ρ ν d'`. -/
theorem dunnettReducedOneSided_ge_bivariate_rpow {p : ℕ} (hp : 2 ≤ p)
    {ρ ν : ℝ} (hν : 0 < ν) (d' : ℝ) :
    (dunnettReducedOneSided 2 ρ ν d') ^ ((p : ℝ) / 2) ≤ dunnettReducedOneSided p ρ ν d' := by
  rw [dunnettReducedOneSided_def, dunnettReducedOneSided_def]
  exact dunnett_jensen_rpow_half hν hp
    (fun w u ↦ stdNormalCDF ((d' * w - √ρ * u) / √(1 - ρ)))
    (measurable_stdNormalCDF.comp (by
      change Measurable (fun q : ℝ × ℝ ↦ (d' * q.1 - √ρ * q.2) / √(1 - ρ)); fun_prop))
    (fun _ _ _ ↦ stdNormalCDF_nonneg _) (fun _ _ _ ↦ stdNormalCDF_le_one _)

/-- **Dunnett--Sobel two-sided product inequality (`eq:11`, general `p ≥ 2`)**:
For all `p ≥ 2`, `ρ ∈ [0, 1)`, `ν > 0`, and `0 ≤ d''`,
`(dunnettReducedTwoSided 2 ρ ν d'') ^ (p / 2) ≤ dunnettReducedTwoSided p ρ ν d''`. -/
theorem dunnettReducedTwoSided_ge_bivariate_rpow {p : ℕ} (hp : 2 ≤ p)
    {ρ ν d'' : ℝ} (hρ1 : ρ < 1) (hν : 0 < ν) (hd'' : 0 ≤ d'') :
    (dunnettReducedTwoSided 2 ρ ν d'') ^ ((p : ℝ) / 2) ≤ dunnettReducedTwoSided p ρ ν d'' := by
  rw [dunnettReducedTwoSided_def, dunnettReducedTwoSided_def]
  have hden : 0 < √(1 - ρ) := Real.sqrt_pos.mpr (sub_pos.mpr hρ1)
  exact dunnett_jensen_rpow_half hν hp
    (fun w u ↦ stdNormalCDF ((d'' * w + √ρ * u) / √(1 - ρ)) -
      stdNormalCDF ((-d'' * w + √ρ * u) / √(1 - ρ)))
    ((measurable_stdNormalCDF.comp (by
      change Measurable (fun q : ℝ × ℝ ↦ (d'' * q.1 + √ρ * q.2) / √(1 - ρ)); fun_prop)).sub
      (measurable_stdNormalCDF.comp (by
        change Measurable (fun q : ℝ × ℝ ↦ (-d'' * q.1 + √ρ * q.2) / √(1 - ρ)); fun_prop)))
    (fun w u hw ↦ sub_nonneg.mpr (monotone_stdNormalCDF (div_le_div_of_nonneg_right
      (by linarith [mul_nonneg hd'' hw.le]) hden.le)))
    (fun w u _ ↦ by
      linarith [stdNormalCDF_le_one ((d'' * w + √ρ * u) / √(1 - ρ)),
        stdNormalCDF_nonneg ((-d'' * w + √ρ * u) / √(1 - ρ))])

/-- **Dunnett one-sided marginal product inequality (`eq:8`)**:
For every `p : ℕ`, `ν > 0`, and `d' : ℝ`,
`(dunnettReducedOneSided 1 ρ ν d') ^ p ≤ dunnettReducedOneSided p ρ ν d'`. -/
theorem dunnettReducedOneSided_ge_marginal_pow (p : ℕ) {ρ ν : ℝ} (hν : 0 < ν) (d' : ℝ) :
    (dunnettReducedOneSided 1 ρ ν d') ^ p ≤ dunnettReducedOneSided p ρ ν d' := by
  rw [dunnettReducedOneSided_def, dunnettReducedOneSided_def]
  simpa using dunnett_jensen_marginal_pow hν p
    (fun w u ↦ stdNormalCDF ((d' * w - √ρ * u) / √(1 - ρ)))
    (measurable_stdNormalCDF.comp (by
      change Measurable (fun q : ℝ × ℝ ↦ (d' * q.1 - √ρ * q.2) / √(1 - ρ)); fun_prop))
    (fun _ _ _ ↦ stdNormalCDF_nonneg _) (fun _ _ _ ↦ stdNormalCDF_le_one _)

/-- **Dunnett two-sided marginal product inequality (companion to `eq:8`)**:
For every `p : ℕ`, `ρ < 1`, `ν > 0`, and `0 ≤ d''`,
`(dunnettReducedTwoSided 1 ρ ν d'') ^ p ≤ dunnettReducedTwoSided p ρ ν d''`. -/
theorem dunnettReducedTwoSided_ge_marginal_pow (p : ℕ) {ρ ν d'' : ℝ} (hρ1 : ρ < 1)
    (hν : 0 < ν) (hd'' : 0 ≤ d'') :
    (dunnettReducedTwoSided 1 ρ ν d'') ^ p ≤ dunnettReducedTwoSided p ρ ν d'' := by
  rw [dunnettReducedTwoSided_def, dunnettReducedTwoSided_def]
  have hden : 0 < √(1 - ρ) := Real.sqrt_pos.mpr (sub_pos.mpr hρ1)
  simpa using dunnett_jensen_marginal_pow hν p
    (fun w u ↦ stdNormalCDF ((d'' * w + √ρ * u) / √(1 - ρ)) -
      stdNormalCDF ((-d'' * w + √ρ * u) / √(1 - ρ)))
    ((measurable_stdNormalCDF.comp (by
      change Measurable (fun q : ℝ × ℝ ↦ (d'' * q.1 + √ρ * q.2) / √(1 - ρ)); fun_prop)).sub
      (measurable_stdNormalCDF.comp (by
        change Measurable (fun q : ℝ × ℝ ↦ (-d'' * q.1 + √ρ * q.2) / √(1 - ρ)); fun_prop)))
    (fun w u hw ↦ sub_nonneg.mpr (monotone_stdNormalCDF (div_le_div_of_nonneg_right
      (by linarith [mul_nonneg hd'' hw.le]) hden.le)))
    (fun w u _ ↦ by
      linarith [stdNormalCDF_le_one ((d'' * w + √ρ * u) / √(1 - ρ)),
        stdNormalCDF_nonneg ((-d'' * w + √ρ * u) / √(1 - ρ))])

/-- **Probabilistic Dunnett--Sobel one-sided inequality (`eq:10`, general `p ≥ 2`)**:
For `p ≥ 2` equicorrelated contrasts at correlation `ρ ∈ [0, 1)` studentized by an independent
scale `s` (`w = s / σ` with density `chiSqScalePDF ν`), the joint one-sided probability is at
least the `(p / 2)`-th power of the bivariate probability. -/
theorem prob_dunnettOneSided_ge_bivariate_rpow
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {p : ℕ} (hp : 2 ≤ p) {ρ σ ν d' : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hσ : 0 < σ) (hν : 0 < ν)
    {z : Fin p → Ω → ℝ} {s : Ω → ℝ} (hs : Measurable s)
    {U : Ω → ℝ} (hU : Measurable U) (hU_law : HasLaw U (gaussianReal 0 1) P)
    {V : Fin p → Ω → ℝ} (hV_indep : iIndepFun V P) (hV_law : ∀ i, HasLaw (V i) (gaussianReal 0 1) P)
    (hindep : IndepFun (fun ω i ↦ V i ω) (fun ω ↦ (U ω, s ω)) P) (hsU : IndepFun s U P)
    (hw_law : HasLaw (fun ω ↦ s ω / σ)
      (volume.withDensity fun r ↦ ENNReal.ofReal (chiSqScalePDF ν r)) P)
    (hz : ∀ i ω, z i ω / σ = √ρ * U ω + √(1 - ρ) * V i ω) :
    (P.real {ω | z ⟨0, by omega⟩ ω < d' * s ω ∧ z ⟨1, by omega⟩ ω < d' * s ω}) ^
        ((p : ℝ) / 2) ≤
      P.real {ω | ∀ i : Fin p, z i ω < d' * s ω} := by
  have hlam : ∀ _ : Fin p, |√ρ| < 1 := fun _ ↦ by
    rw [abs_of_nonneg (Real.sqrt_nonneg ρ), ← Real.sqrt_one]; exact Real.sqrt_lt_sqrt hρ0 hρ1
  have hrhs : P.real {ω | ∀ i : Fin p, z i ω < d' * s ω} = dunnettReducedOneSided p ρ ν d' := by
    rw [prob_productLoading_lt_mul_eq hσ hν hlam hs hU hU_law hV_indep hV_law hindep hsU hw_law
      (fun i ω ↦ by simpa [Real.sq_sqrt hρ0] using hz i ω),
      equicorrelated_oneSided_integral_eq p hρ0 ν d', dunnettReducedOneSided_def]
  let idx2 : Fin 2 → Fin p := ![⟨0, by omega⟩, ⟨1, by omega⟩]
  have hinj : Function.Injective idx2 := by
    intro a b hab; fin_cases a <;> fin_cases b <;> simp_all [idx2]
  have hind2 : IndepFun (fun ω j ↦ V (idx2 j) ω) (fun ω ↦ (U ω, s ω)) P := by
    change IndepFun ((fun f j ↦ f (idx2 j)) ∘ fun ω i ↦ V i ω)
      (id ∘ fun ω ↦ (U ω, s ω)) P
    exact hindep.comp (Measurable.of_eval fun j ↦ measurable_pi_apply (idx2 j)) measurable_id
  have hlhs : P.real {ω | z ⟨0, by omega⟩ ω < d' * s ω ∧ z ⟨1, by omega⟩ ω < d' * s ω} =
      dunnettReducedOneSided 2 ρ ν d' := by
    have hset : {ω | z ⟨0, by omega⟩ ω < d' * s ω ∧ z ⟨1, by omega⟩ ω < d' * s ω} =
        {ω | ∀ j : Fin 2, z (idx2 j) ω < d' * s ω} := by
      ext ω; simp only [mem_ofPred_eq, Fin.forall_fin_two, idx2, Matrix.cons_val_zero,
        Matrix.cons_val_one]
    rw [hset, dunnettReducedOneSided_bivariate_eq hρ0 hρ1 hσ hν hs hU hU_law
      (hV_indep.precomp hinj) (fun j ↦ hV_law (idx2 j)) hind2 hsU hw_law
      (fun j ω ↦ hz (idx2 j) ω), ← dunnettReducedOneSided_def]
    exact dunnettReducedOneSided_two_rpow_half ρ ν d'
  rw [hlhs, hrhs]
  exact dunnettReducedOneSided_ge_bivariate_rpow hp hν d'

/-- **Probabilistic Dunnett--Sobel two-sided inequality (`eq:11`, general `p ≥ 2`)**:
For `p ≥ 2` equicorrelated contrasts at correlation `ρ ∈ [0, 1)` studentized by an independent
scale `s > 0` (`w = s / σ` with density `chiSqScalePDF ν`) and `0 ≤ d''`, the joint two-sided
probability is at least the `(p / 2)`-th power of the bivariate probability. -/
theorem prob_dunnettTwoSided_ge_bivariate_rpow
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {p : ℕ} (hp : 2 ≤ p) {ρ σ ν d'' : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hσ : 0 < σ)
    (hν : 0 < ν) (hd'' : 0 ≤ d'')
    {z : Fin p → Ω → ℝ} {s : Ω → ℝ} (hs : Measurable s) (hs_pos : ∀ ω, 0 < s ω)
    {U : Ω → ℝ} (hU : Measurable U) (hU_law : HasLaw U (gaussianReal 0 1) P)
    {V : Fin p → Ω → ℝ} (hV_indep : iIndepFun V P) (hV_law : ∀ i, HasLaw (V i) (gaussianReal 0 1) P)
    (hindep : IndepFun (fun ω i ↦ V i ω) (fun ω ↦ (U ω, s ω)) P) (hsU : IndepFun s U P)
    (hw_law : HasLaw (fun ω ↦ s ω / σ)
      (volume.withDensity fun r ↦ ENNReal.ofReal (chiSqScalePDF ν r)) P)
    (hz : ∀ i ω, z i ω / σ = √ρ * U ω + √(1 - ρ) * V i ω) :
    (P.real {ω | |z ⟨0, by omega⟩ ω| < d'' * s ω ∧ |z ⟨1, by omega⟩ ω| < d'' * s ω}) ^
        ((p : ℝ) / 2) ≤
      P.real {ω | ∀ i : Fin p, |z i ω| < d'' * s ω} := by
  have hlam : ∀ _ : Fin p, |√ρ| < 1 := fun _ ↦ by
    rw [abs_of_nonneg (Real.sqrt_nonneg ρ), ← Real.sqrt_one]; exact Real.sqrt_lt_sqrt hρ0 hρ1
  have hrhs : P.real {ω | ∀ i : Fin p, |z i ω| < d'' * s ω} =
      dunnettReducedTwoSided p ρ ν d'' := by
    rw [prob_productLoading_abs_lt_mul_eq hσ hν hd'' hlam hs hs_pos hU hU_law hV_indep hV_law
      hindep hsU hw_law (fun i ω ↦ by simpa [Real.sq_sqrt hρ0] using hz i ω),
      equicorrelated_twoSided_integral_eq p hρ0 ν d'', dunnettReducedTwoSided_def]
  let idx2 : Fin 2 → Fin p := ![⟨0, by omega⟩, ⟨1, by omega⟩]
  have hinj : Function.Injective idx2 := by
    intro a b hab; fin_cases a <;> fin_cases b <;> simp_all [idx2]
  have hind2 : IndepFun (fun ω j ↦ V (idx2 j) ω) (fun ω ↦ (U ω, s ω)) P := by
    change IndepFun ((fun f j ↦ f (idx2 j)) ∘ fun ω i ↦ V i ω)
      (id ∘ fun ω ↦ (U ω, s ω)) P
    exact hindep.comp (Measurable.of_eval fun j ↦ measurable_pi_apply (idx2 j)) measurable_id
  have hlhs : P.real {ω | |z ⟨0, by omega⟩ ω| < d'' * s ω ∧ |z ⟨1, by omega⟩ ω| < d'' * s ω} =
      dunnettReducedTwoSided 2 ρ ν d'' := by
    have hset : {ω | |z ⟨0, by omega⟩ ω| < d'' * s ω ∧ |z ⟨1, by omega⟩ ω| < d'' * s ω} =
        {ω | ∀ j : Fin 2, |z (idx2 j) ω| < d'' * s ω} := by
      ext ω; simp only [mem_ofPred_eq, Fin.forall_fin_two, idx2, Matrix.cons_val_zero,
        Matrix.cons_val_one]
    rw [hset, dunnettReducedTwoSided_bivariate_eq hρ0 hρ1 hσ hν hd'' hs hs_pos hU hU_law
      (hV_indep.precomp hinj) (fun j ↦ hV_law (idx2 j)) hind2 hsU hw_law
      (fun j ω ↦ hz (idx2 j) ω), ← dunnettReducedTwoSided_def]
    exact dunnettReducedTwoSided_two_rpow_half ρ ν d''
  rw [hlhs, hrhs]
  exact dunnettReducedTwoSided_ge_bivariate_rpow hp hρ1 hν hd''

/-- **Probabilistic Dunnett one-sided marginal product inequality (`eq:8`)**:
For `p ≥ 1` equicorrelated contrasts at correlation `ρ ∈ [0, 1)` studentized by an independent
scale `s` (`w = s / σ` with density `chiSqScalePDF ν`), the joint one-sided probability is at
least the `p`-th power of the marginal probability. -/
theorem prob_dunnettOneSided_ge_marginal_pow
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {p : ℕ} (hp : 1 ≤ p) {ρ σ ν d' : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hσ : 0 < σ) (hν : 0 < ν)
    {z : Fin p → Ω → ℝ} {s : Ω → ℝ} (hs : Measurable s)
    {U : Ω → ℝ} (hU : Measurable U) (hU_law : HasLaw U (gaussianReal 0 1) P)
    {V : Fin p → Ω → ℝ} (hV_indep : iIndepFun V P) (hV_law : ∀ i, HasLaw (V i) (gaussianReal 0 1) P)
    (hindep : IndepFun (fun ω i ↦ V i ω) (fun ω ↦ (U ω, s ω)) P) (hsU : IndepFun s U P)
    (hw_law : HasLaw (fun ω ↦ s ω / σ)
      (volume.withDensity fun r ↦ ENNReal.ofReal (chiSqScalePDF ν r)) P)
    (hz : ∀ i ω, z i ω / σ = √ρ * U ω + √(1 - ρ) * V i ω) :
    (P.real {ω | z ⟨0, by omega⟩ ω < d' * s ω}) ^ p ≤
      P.real {ω | ∀ i : Fin p, z i ω < d' * s ω} := by
  have hlam : ∀ _ : Fin p, |√ρ| < 1 := fun _ ↦ by
    rw [abs_of_nonneg (Real.sqrt_nonneg ρ), ← Real.sqrt_one]; exact Real.sqrt_lt_sqrt hρ0 hρ1
  have hrhs : P.real {ω | ∀ i : Fin p, z i ω < d' * s ω} = dunnettReducedOneSided p ρ ν d' := by
    rw [prob_productLoading_lt_mul_eq hσ hν hlam hs hU hU_law hV_indep hV_law hindep hsU hw_law
      (fun i ω ↦ by simpa [Real.sq_sqrt hρ0] using hz i ω),
      equicorrelated_oneSided_integral_eq p hρ0 ν d', dunnettReducedOneSided_def]
  let idx1 : Fin 1 → Fin p := ![⟨0, by omega⟩]
  have hinj : Function.Injective idx1 := fun a b _ ↦ Subsingleton.elim a b
  have hind1 : IndepFun (fun ω j ↦ V (idx1 j) ω) (fun ω ↦ (U ω, s ω)) P := by
    change IndepFun ((fun f j ↦ f (idx1 j)) ∘ fun ω i ↦ V i ω)
      (id ∘ fun ω ↦ (U ω, s ω)) P
    exact hindep.comp (Measurable.of_eval fun j ↦ measurable_pi_apply (idx1 j)) measurable_id
  have hlhs : P.real {ω | z ⟨0, by omega⟩ ω < d' * s ω} = dunnettReducedOneSided 1 ρ ν d' := by
    have hset : {ω | z ⟨0, by omega⟩ ω < d' * s ω} =
        {ω | ∀ j : Fin 1, z (idx1 j) ω < d' * s ω} := by
      ext ω; simp [idx1]
    rw [hset, prob_productLoading_lt_mul_eq hσ hν (fun _ ↦ hlam ⟨0, by omega⟩) hs hU hU_law
      (hV_indep.precomp hinj) (fun j ↦ hV_law (idx1 j)) hind1 hsU hw_law
      (fun j ω ↦ by simpa [Real.sq_sqrt hρ0] using hz (idx1 j) ω),
      equicorrelated_oneSided_integral_eq 1 hρ0 ν d', dunnettReducedOneSided_def]
  rw [hlhs, hrhs]
  exact dunnettReducedOneSided_ge_marginal_pow p hν d'

/-- **Probabilistic Dunnett two-sided marginal product inequality (companion to `eq:8`)**:
For `p ≥ 1` equicorrelated contrasts at correlation `ρ ∈ [0, 1)` studentized by an independent
scale `s > 0` (`w = s / σ` with density `chiSqScalePDF ν`) and `0 ≤ d''`, the joint two-sided
probability is at least the `p`-th power of the marginal probability. -/
theorem prob_dunnettTwoSided_ge_marginal_pow
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {p : ℕ} (hp : 1 ≤ p) {ρ σ ν d'' : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hσ : 0 < σ)
    (hν : 0 < ν) (hd'' : 0 ≤ d'')
    {z : Fin p → Ω → ℝ} {s : Ω → ℝ} (hs : Measurable s) (hs_pos : ∀ ω, 0 < s ω)
    {U : Ω → ℝ} (hU : Measurable U) (hU_law : HasLaw U (gaussianReal 0 1) P)
    {V : Fin p → Ω → ℝ} (hV_indep : iIndepFun V P) (hV_law : ∀ i, HasLaw (V i) (gaussianReal 0 1) P)
    (hindep : IndepFun (fun ω i ↦ V i ω) (fun ω ↦ (U ω, s ω)) P) (hsU : IndepFun s U P)
    (hw_law : HasLaw (fun ω ↦ s ω / σ)
      (volume.withDensity fun r ↦ ENNReal.ofReal (chiSqScalePDF ν r)) P)
    (hz : ∀ i ω, z i ω / σ = √ρ * U ω + √(1 - ρ) * V i ω) :
    (P.real {ω | |z ⟨0, by omega⟩ ω| < d'' * s ω}) ^ p ≤
      P.real {ω | ∀ i : Fin p, |z i ω| < d'' * s ω} := by
  have hlam : ∀ _ : Fin p, |√ρ| < 1 := fun _ ↦ by
    rw [abs_of_nonneg (Real.sqrt_nonneg ρ), ← Real.sqrt_one]; exact Real.sqrt_lt_sqrt hρ0 hρ1
  have hrhs : P.real {ω | ∀ i : Fin p, |z i ω| < d'' * s ω} =
      dunnettReducedTwoSided p ρ ν d'' := by
    rw [prob_productLoading_abs_lt_mul_eq hσ hν hd'' hlam hs hs_pos hU hU_law hV_indep hV_law
      hindep hsU hw_law (fun i ω ↦ by simpa [Real.sq_sqrt hρ0] using hz i ω),
      equicorrelated_twoSided_integral_eq p hρ0 ν d'', dunnettReducedTwoSided_def]
  let idx1 : Fin 1 → Fin p := ![⟨0, by omega⟩]
  have hinj : Function.Injective idx1 := fun a b _ ↦ Subsingleton.elim a b
  have hind1 : IndepFun (fun ω j ↦ V (idx1 j) ω) (fun ω ↦ (U ω, s ω)) P := by
    change IndepFun ((fun f j ↦ f (idx1 j)) ∘ fun ω i ↦ V i ω)
      (id ∘ fun ω ↦ (U ω, s ω)) P
    exact hindep.comp (Measurable.of_eval fun j ↦ measurable_pi_apply (idx1 j)) measurable_id
  have hlhs : P.real {ω | |z ⟨0, by omega⟩ ω| < d'' * s ω} = dunnettReducedTwoSided 1 ρ ν d'' := by
    have hset : {ω | |z ⟨0, by omega⟩ ω| < d'' * s ω} =
        {ω | ∀ j : Fin 1, |z (idx1 j) ω| < d'' * s ω} := by
      ext ω; simp [idx1]
    rw [hset, prob_productLoading_abs_lt_mul_eq hσ hν hd'' (fun _ ↦ hlam ⟨0, by omega⟩) hs hs_pos
      hU hU_law (hV_indep.precomp hinj) (fun j ↦ hV_law (idx1 j)) hind1 hsU hw_law
      (fun j ω ↦ by simpa [Real.sq_sqrt hρ0] using hz (idx1 j) ω),
      equicorrelated_twoSided_integral_eq 1 hρ0 ν d'', dunnettReducedTwoSided_def]
  rw [hlhs, hrhs]
  exact dunnettReducedTwoSided_ge_marginal_pow p hρ1 hν hd''

/-- **Counterexample to `p = 1` equality in `eq:10`**:
At `p = 1`, `ρ = 1/2`, `d' = 0`, and any `ν > 0`, `dunnettReducedOneSided 1 (1/2) ν 0 = 1/2`
whereas `(dunnettReducedOneSided 2 (1/2) ν 0) ^ (1/2) = (1/3) ^ (1/2) > 1/2`. Thus the `p = 1`
equality remark in `dunnett_arxiv_19.10.2026.tex:231` holds for the marginal bound (`eq:8`), not
for the bivariate exponent `p / 2` in `eq:10`. -/
theorem dunnettReducedOneSided_one_lt_bivariate_sqrt {ν : ℝ} (hν : 0 < ν) :
    dunnettReducedOneSided 1 (1 / 2) ν 0 <
      (dunnettReducedOneSided 2 (1 / 2) ν 0) ^ ((1 : ℝ) / 2) := by
  have hcdf_pow : ∀ n : ℕ,
      ∫ u : ℝ, (stdNormalCDF (-u)) ^ n * stdNormalPDF u = 1 / ((n : ℝ) + 1) := by
    intro n
    have hneg : ∫ u : ℝ, (stdNormalCDF (-u)) ^ n * stdNormalPDF u =
        ∫ u : ℝ, (stdNormalCDF u) ^ n * stdNormalPDF u := by
      rw [← integral_neg_eq_self]; congr 1 with u; simp
    rw [hneg]
    have hderiv : ∀ x : ℝ, HasDerivAt (fun t ↦ (stdNormalCDF t) ^ (n + 1) / ((n : ℝ) + 1))
        ((stdNormalCDF x) ^ n * stdNormalPDF x) x := fun x ↦ by
      have hc : HasDerivAt (fun t ↦ (stdNormalCDF t) ^ (n + 1))
          (((n + 1 : ℕ) : ℝ) * (stdNormalCDF x) ^ n * stdNormalPDF x) x :=
        (hasDerivAt_stdNormalCDF x).pow (n + 1)
      convert hc.div_const ((n : ℝ) + 1) using 1
      have hne : (n : ℝ) + 1 ≠ 0 := by positivity
      push_cast; field_simp [hne]
    have hint : Integrable (fun u : ℝ ↦ (stdNormalCDF u) ^ n * stdNormalPDF u) :=
      integrable_stdNormalPDF.bdd_mul (c := 1)
        (measurable_stdNormalCDF.pow_const n).aestronglyMeasurable
        (Filter.Eventually.of_forall fun u ↦ by
          rw [Real.norm_of_nonneg (pow_nonneg (stdNormalCDF_nonneg u) n)]
          exact pow_le_one₀ (stdNormalCDF_nonneg u) (stdNormalCDF_le_one u))
    have htop : Filter.Tendsto stdNormalCDF Filter.atTop (nhds 1) := by
      rw [funext stdNormalCDF_def]; exact ProbabilityTheory.tendsto_cdf_atTop (gaussianReal 0 1)
    have hbot : Filter.Tendsto stdNormalCDF Filter.atBot (nhds 0) := by
      rw [funext stdNormalCDF_def]; exact ProbabilityTheory.tendsto_cdf_atBot (gaussianReal 0 1)
    have hlim_top : Filter.Tendsto (fun t ↦ (stdNormalCDF t) ^ (n + 1) / ((n : ℝ) + 1))
        Filter.atTop (nhds (1 / ((n : ℝ) + 1))) := by
      simpa using (htop.pow (n + 1)).div_const ((n : ℝ) + 1)
    have hlim_bot : Filter.Tendsto (fun t ↦ (stdNormalCDF t) ^ (n + 1) / ((n : ℝ) + 1))
        Filter.atBot (nhds 0) := by
      simpa using (hbot.pow (n + 1)).div_const ((n : ℝ) + 1)
    simpa using integral_of_hasDerivAt_of_tendsto hderiv hint hlim_bot hlim_top
  have harg : ∀ w u : ℝ, (0 * w - √(1 / 2) * u) / √(1 - 1 / 2) = -u := fun w u ↦ by
    have h12 : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
    have hne : √(1 / 2 : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    rw [zero_mul, zero_sub, h12]; field_simp [hne]
  have hval : ∀ n : ℕ, dunnettReducedOneSided n (1 / 2) ν 0 = 1 / ((n : ℝ) + 1) := fun n ↦ by
    rw [dunnettReducedOneSided_def]
    simp_rw [harg, hcdf_pow n, integral_const_mul, integral_chiSqScalePDF_eq_one_of_pos hν, mul_one]
  rw [hval 1, hval 2]; norm_num
  rw [← Real.sqrt_eq_rpow, Real.lt_sqrt (by norm_num)]; norm_num

end

end Papers.arxiv_2610_26115
