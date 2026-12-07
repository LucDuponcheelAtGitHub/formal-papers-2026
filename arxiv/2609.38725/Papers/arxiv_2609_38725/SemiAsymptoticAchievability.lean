module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adeel Mahmood, "Joint Source-Channel Coding
   of Gaussian Sources over Block Erasure Channels: Nonasymptotic Bounds and Channel-Uniform
   Normal Approximations", arXiv:2609.38725 (v2), https://arxiv.org/abs/2609.38725v2. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_38725.Codes
public import TauCeti.Probability.Distributions.Logistic.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Data.EReal.Operations
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Instances.EReal.Lemmas
import Papers.arxiv_2609_38725.GaussianSmoothing
import Papers.arxiv_2609_38725.NonasymptoticAchievability
import Papers.arxiv_2609_38725.SphericalCap
import Papers.arxiv_2609_38725.SphericalCapCLT
import TauCeti.Probability.Distributions.Gaussian.Cdf

/-!
# Channel-Uniform Semi-Asymptotic Achievability for GMS–BLEC Coding

Logistic random-threshold representation, semi-asymptotic Poisson–binomial and Gaussian normal
bounds, and channel-uniform semi-asymptotic achievability for `arXiv:2609.38725v2` under standard
Lean axioms:

1. **Logistic random-threshold representation**: exact identity
   $\Psi_j(\rho) = \mathbb{P}[W + U \ge J_n]$ under $U \sim \mathrm{Logistic}(0, 1)$, integrability
   of $|U|$, and exact first absolute moment $\mathbb{E}[|U|] = 2 \log 2$.
2. **Semi-asymptotic Poisson–binomial normal bound**: $O(k^{-1/2})$ reduction of
   `nonasymptoticAchievabilityBound` to a Poisson–binomial mixture of `gaussianQ` tails with
   constants $(k_0, K)$ depending only on $\delta = d / \sigma^2$, plus operational code existence.
3. **Semi-asymptotic single-normal-tail bound**: combination with source-induced Gaussian smoothing
   replacing the Poisson–binomial mixture by a single normal tail `gaussianQ` evaluated at
   $(\mu_n - k R(d) - \frac{1}{2} \log k) / S_{n, k}$, with constants $(k_0, D)$ depending only on
   $\delta = d / \sigma^2$ and $m$.
4. **Channel-uniform semi-asymptotic achievability**: uniform two-regime quantile inversion
   using `stdNormalUpperQuantile` yielding channel-uniform $(d, \epsilon, n, k)$ source–channel
   code achievability with constants $(k_0, C)$ depending only on
   $(\delta = d / \sigma^2, \epsilon, m)$.

## Main declarations

- `Papers.arxiv_2609_38725.integrable_abs_logisticMeasure_zero_one`,
  `Papers.arxiv_2609_38725.integral_abs_logisticMeasure_zero_one`,
  `Papers.arxiv_2609_38725.logistic_tail_real_eq`,
  `Papers.arxiv_2609_38725.achievabilityKernel_eq_logistic_tail`
- `Papers.arxiv_2609_38725.abs_nonasymptoticAchievabilityBound_sub_poisson_binomial_le`,
  `Papers.arxiv_2609_38725.semi_asymptotic_poisson_binomial_bound_of_delta`,
  `Papers.arxiv_2609_38725.semi_asymptotic_poisson_binomial_bound`,
  `Papers.arxiv_2609_38725.exists_jscc_code_of_poisson_binomial_normal`
- `Papers.arxiv_2609_38725.abs_nonasymptoticAchievabilityBound_sub_normal_le`,
  `Papers.arxiv_2609_38725.semi_asymptotic_normal_bound_of_delta`,
  `Papers.arxiv_2609_38725.semi_asymptotic_normal_bound`,
  `Papers.arxiv_2609_38725.exists_jscc_code_of_normal_bound`
- `Papers.arxiv_2609_38725.channel_uniform_achievability_of_delta`,
  `Papers.arxiv_2609_38725.semi_asymptotic_achievability`

## Source correspondence

Corresponds to `main.tex` (`arXiv:2609.38725v2`):
- Section III, Theorem 2 (`\label{asymp_thm_achievability}`, L982–995), Proposition 3
  (`\label{semiasympt}`, L1001–1016), and Proposition 4 (`\label{9y,n}`, L1018–1044), and
- Appendix D (`\label{498780343}`,
  L2366–2775).

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2609_38725

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators ENNReal NNReal Topology

/-! ### 1. Logistic random-threshold representation -/

private lemma logisticMeasure_singleton (m s y : ℝ) :
    TauCeti.Probability.logisticMeasure m s {y} = 0 := by
  rw [TauCeti.Probability.logisticMeasure_eq_withDensity,
    withDensity_apply _ (measurableSet_singleton y)]
  simp

private lemma logisticPDFReal_zero_one_neg (u : ℝ) :
    TauCeti.Probability.logisticPDFReal 0 1 (-u) =
      TauCeti.Probability.logisticPDFReal 0 1 u := by
  rw [TauCeti.Probability.logisticPDFReal_of_pos zero_lt_one,
    TauCeti.Probability.logisticPDFReal_of_pos zero_lt_one]
  simp only [sub_zero, div_one, one_mul, neg_neg]
  have hexp_pos : 0 < Real.exp (-u) := Real.exp_pos (-u)
  have h1 : Real.exp u = (Real.exp (-u))⁻¹ := by rw [Real.exp_neg, inv_inv]
  rw [h1]
  field_simp [hexp_pos.ne']
  ring

private lemma one_sub_sigmoid_eq_inv_one_add_exp (u : ℝ) :
    1 - Real.sigmoid u = (1 + Real.exp u)⁻¹ := by
  rw [Real.sigmoid_def, Real.exp_neg]
  have hexp : 0 < Real.exp u := Real.exp_pos u
  field_simp [hexp.ne']
  ring

private lemma one_sub_sigmoid_eq_div (u : ℝ) :
    1 - Real.sigmoid u = Real.exp (-u) / (1 + Real.exp (-u)) := by
  rw [Real.sigmoid_def]
  have hden : 0 < 1 + Real.exp (-u) := by positivity
  field_simp [hden.ne']
  ring

private lemma integrableOn_and_integral_mul_logisticPDFReal_Ioi :
    IntegrableOn (fun u : ℝ ↦ u * TauCeti.Probability.logisticPDFReal 0 1 u) (Ioi 0) ∧
      (∫ u in Ioi (0 : ℝ), u * TauCeti.Probability.logisticPDFReal 0 1 u) = Real.log 2 := by
  let g : ℝ → ℝ := fun u ↦ -(u * (1 - Real.sigmoid u)) - Real.log (1 + Real.exp (-u))
  let g' : ℝ → ℝ := fun u ↦ u * TauCeti.Probability.logisticPDFReal 0 1 u
  have hderiv : ∀ u ∈ Ici (0 : ℝ), HasDerivAt g (g' u) u := by
    intro u _
    have hs : HasDerivAt Real.sigmoid (TauCeti.Probability.logisticPDFReal 0 1 u) u := by
      simpa using TauCeti.Probability.hasDerivAt_sigmoid_logisticPDFReal zero_lt_one 0 u
    have h1ms : HasDerivAt (fun x ↦ 1 - Real.sigmoid x)
        (-TauCeti.Probability.logisticPDFReal 0 1 u) u := by
      convert (hasDerivAt_const u (1 : ℝ)).sub hs using 1
      ring
    have hprod : HasDerivAt (fun x ↦ -(x * (1 - Real.sigmoid x)))
        (u * TauCeti.Probability.logisticPDFReal 0 1 u - (1 - Real.sigmoid u)) u := by
      have hid : HasDerivAt (fun x : ℝ ↦ x) 1 u := hasDerivAt_id u
      have hm := hid.fun_mul h1ms
      convert hm.fun_neg using 1
      ring
    have hexp : HasDerivAt (fun x ↦ 1 + Real.exp (-x)) (-Real.exp (-u)) u := by
      have hid : HasDerivAt (fun x : ℝ ↦ x) 1 u := hasDerivAt_id u
      have ha := (hasDerivAt_const u (1 : ℝ)).fun_add hid.fun_neg.exp
      convert ha using 1
      ring
    have hlog : HasDerivAt (fun x ↦ Real.log (1 + Real.exp (-x)))
        (-Real.exp (-u) / (1 + Real.exp (-u))) u :=
      hexp.log (by positivity : 1 + Real.exp (-u) ≠ 0)
    have hdiff := hprod.fun_sub hlog
    convert hdiff using 1
    rw [one_sub_sigmoid_eq_div]
    ring
  have hg'_nonneg : ∀ u ∈ Ioi (0 : ℝ), 0 ≤ g' u := fun u hu ↦
    mul_nonneg hu.out.le (TauCeti.Probability.logisticPDFReal_nonneg 0 1 u)
  have htend : Tendsto g atTop (𝓝 0) := by
    have ht1 : Tendsto (fun u : ℝ ↦ u * (1 - Real.sigmoid u)) atTop (𝓝 0) := by
      have hexp0 : Tendsto (fun u : ℝ ↦ u * Real.exp (-u)) atTop (𝓝 0) := by
        simpa using Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hexp0 ?_ ?_
      · filter_upwards [eventually_ge_atTop (0 : ℝ)] with u hu
        exact mul_nonneg hu (sub_nonneg.mpr (Real.sigmoid_le_one u))
      · filter_upwards [eventually_ge_atTop (0 : ℝ)] with u hu
        rw [one_sub_sigmoid_eq_div]
        have hden : 1 ≤ 1 + Real.exp (-u) := by linarith [Real.exp_pos (-u)]
        exact mul_le_mul_of_nonneg_left
          (div_le_self (Real.exp_pos (-u)).le hden) hu
    have ht2 : Tendsto (fun u : ℝ ↦ Real.log (1 + Real.exp (-u))) atTop (𝓝 0) := by
      have hexp_neg : Tendsto (fun u : ℝ ↦ Real.exp (-u)) atTop (𝓝 0) :=
        Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
      have hadd : Tendsto (fun u : ℝ ↦ 1 + Real.exp (-u)) atTop (𝓝 (1 + 0)) :=
        tendsto_const_nhds.add hexp_neg
      have hcomp := (Real.continuousAt_log (by norm_num : (1 : ℝ) + 0 ≠ 0)).tendsto.comp hadd
      simpa only [Function.comp_def, add_zero, Real.log_one] using hcomp
    simpa [g] using ht1.neg.sub ht2
  have hg0 : g 0 = -Real.log 2 := by
    simp [g, show (1 : ℝ) + 1 = 2 by norm_num]
  refine ⟨integrableOn_Ioi_deriv_of_nonneg' hderiv hg'_nonneg htend, ?_⟩
  rw [integral_Ioi_of_hasDerivAt_of_nonneg' hderiv hg'_nonneg htend, hg0]
  ring

private lemma measurePreserving_neg_Iio :
    MeasurePreserving (fun u : ℝ ↦ -u) (volume.restrict (Iio 0)) (volume.restrict (Ioi 0)) := by
  have hpre : Neg.neg ⁻¹' Ioi (0 : ℝ) = Iio 0 := by ext x; simp
  simpa only [hpre] using
    (Measure.measurePreserving_neg (volume : Measure ℝ)).restrict_preimage_emb
      (Homeomorph.neg ℝ).measurableEmbedding (Ioi 0)

/-- Integrability of `|u|` under the standard logistic law `logisticMeasure 0 1`. -/
theorem integrable_abs_logisticMeasure_zero_one :
    Integrable (fun u : ℝ ↦ |u|) (TauCeti.Probability.logisticMeasure 0 1) := by
  obtain ⟨hint_pos, _⟩ := integrableOn_and_integral_mul_logisticPDFReal_Ioi
  have hint_neg :
      IntegrableOn (fun u : ℝ ↦ (-u) * TauCeti.Probability.logisticPDFReal 0 1 (-u)) (Iio 0) :=
    (measurePreserving_neg_Iio.integrable_comp_emb
      (Homeomorph.neg ℝ).measurableEmbedding).mpr hint_pos
  have hint_Iic :
      IntegrableOn (fun u : ℝ ↦ |u| * TauCeti.Probability.logisticPDFReal 0 1 u) (Iic 0) := by
    have hIio :
        IntegrableOn (fun u : ℝ ↦ |u| * TauCeti.Probability.logisticPDFReal 0 1 u) (Iio 0) := by
      refine hint_neg.congr_fun (fun u hu ↦ ?_) measurableSet_Iio
      dsimp only
      rw [logisticPDFReal_zero_one_neg, abs_of_neg hu]
    exact hIio.congr_set_ae Iio_ae_eq_Iic.symm
  have hint_Ioi :
      IntegrableOn (fun u : ℝ ↦ |u| * TauCeti.Probability.logisticPDFReal 0 1 u) (Ioi 0) := by
    refine hint_pos.congr_fun (fun u hu ↦ ?_) measurableSet_Ioi
    rw [abs_of_pos hu]
  have hint_vol : Integrable (fun u : ℝ ↦ |u| * TauCeti.Probability.logisticPDFReal 0 1 u) := by
    rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0 : ℝ))]
    exact hint_Iic.union hint_Ioi
  rw [TauCeti.Probability.logisticMeasure_eq_withDensity,
    integrable_withDensity_iff (TauCeti.Probability.measurable_logisticPDF 0 1)
      (ae_of_all _ fun _ ↦ by
        rw [TauCeti.Probability.logisticPDF_eq_ofReal]
        exact ENNReal.ofReal_lt_top)]
  refine hint_vol.congr (ae_of_all _ fun u ↦ ?_)
  change |u| * TauCeti.Probability.logisticPDFReal 0 1 u =
    |u| * (TauCeti.Probability.logisticPDF 0 1 u).toReal
  rw [TauCeti.Probability.toReal_logisticPDF]

/-- Exact first absolute moment `∫ |u| ∂logisticMeasure 0 1 = 2 * log 2` of the standard logistic
distribution. -/
theorem integral_abs_logisticMeasure_zero_one :
    (∫ u : ℝ, |u| ∂TauCeti.Probability.logisticMeasure 0 1) = 2 * Real.log 2 := by
  obtain ⟨_, hval_pos⟩ := integrableOn_and_integral_mul_logisticPDFReal_Ioi
  have h_int_abs := integrable_abs_logisticMeasure_zero_one
  rw [TauCeti.Probability.logisticMeasure_eq_withDensity] at h_int_abs ⊢
  have hf_lt : ∀ᵐ u : ℝ, TauCeti.Probability.logisticPDF 0 1 u < ⊤ :=
    ae_of_all _ fun _ ↦ by
      rw [TauCeti.Probability.logisticPDF_eq_ofReal]; exact ENNReal.ofReal_lt_top
  rw [integral_withDensity_eq_integral_toReal_smul
    (TauCeti.Probability.measurable_logisticPDF 0 1) hf_lt]
  have hint_vol : Integrable (fun u : ℝ ↦ |u| * TauCeti.Probability.logisticPDFReal 0 1 u) := by
    have hm :=
      (integrable_withDensity_iff (TauCeti.Probability.measurable_logisticPDF 0 1) hf_lt).mp
        h_int_abs
    refine hm.congr (ae_of_all _ fun u ↦ ?_)
    change |u| * (TauCeti.Probability.logisticPDF 0 1 u).toReal =
      |u| * TauCeti.Probability.logisticPDFReal 0 1 u
    rw [TauCeti.Probability.toReal_logisticPDF]
  have heq_int :
      (∫ x : ℝ, (TauCeti.Probability.logisticPDF 0 1 x).toReal • |x|) =
        ∫ u : ℝ, |u| * TauCeti.Probability.logisticPDFReal 0 1 u := by
    refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
    change (TauCeti.Probability.logisticPDF 0 1 u).toReal • |u| =
      |u| * TauCeti.Probability.logisticPDFReal 0 1 u
    rw [TauCeti.Probability.toReal_logisticPDF, smul_eq_mul, mul_comm]
  rw [heq_int, ← setIntegral_univ, ← Iic_union_Ioi (a := (0 : ℝ)),
    setIntegral_union (Iic_disjoint_Ioi le_rfl) measurableSet_Ioi
      hint_vol.integrableOn hint_vol.integrableOn]
  have hIoi :
      (∫ u in Ioi (0 : ℝ), |u| * TauCeti.Probability.logisticPDFReal 0 1 u) = Real.log 2 := by
    rw [← hval_pos]
    exact setIntegral_congr_fun measurableSet_Ioi fun u hu ↦ by rw [abs_of_pos hu]
  have hIic :
      (∫ u in Iic (0 : ℝ), |u| * TauCeti.Probability.logisticPDFReal 0 1 u) = Real.log 2 := by
    rw [setIntegral_congr_set Iio_ae_eq_Iic.symm]
    have hneg_eq :
        (∫ u in Iio (0 : ℝ), |u| * TauCeti.Probability.logisticPDFReal 0 1 u) =
          ∫ u in Iio (0 : ℝ), (-u) * TauCeti.Probability.logisticPDFReal 0 1 (-u) :=
      setIntegral_congr_fun measurableSet_Iio fun u hu ↦ by
        rw [abs_of_neg hu, logisticPDFReal_zero_one_neg]
    have hmap : (volume.restrict (Iio (0 : ℝ))).map (fun u : ℝ ↦ -u) =
        volume.restrict (Ioi (0 : ℝ)) :=
      measurePreserving_neg_Iio.map_eq
    have hcomp :
        (∫ u in Ioi (0 : ℝ), u * TauCeti.Probability.logisticPDFReal 0 1 u) =
          ∫ u in Iio (0 : ℝ), (-u) * TauCeti.Probability.logisticPDFReal 0 1 (-u) := by
      have hm := (measurable_id.mul (TauCeti.Probability.measurable_logisticPDFReal 0 1))
      have him := integral_map (μ := volume.restrict (Iio (0 : ℝ)))
        (φ := fun u : ℝ ↦ -u) (f := fun u : ℝ ↦ u * TauCeti.Probability.logisticPDFReal 0 1 u)
        measurable_neg.aemeasurable hm.aestronglyMeasurable
      rw [hmap] at him
      exact him
    rw [hneg_eq, ← hcomp, hval_pos]
  rw [hIic, hIoi]
  ring

/-- Complementary cumulative probability `ℙ[U ≥ x] = (1 + exp x)⁻¹` of `U ~ Logistic(0, 1)`. -/
theorem logistic_tail_real_eq (x : ℝ) :
    (TauCeti.Probability.logisticMeasure 0 1).real (Ici x) = (1 + Real.exp x)⁻¹ := by
  let μ := TauCeti.Probability.logisticMeasure 0 1
  let _ : IsProbabilityMeasure μ :=
    TauCeti.Probability.isProbabilityMeasure_logisticMeasure zero_lt_one 0
  have hIic_eq : μ (Iic x) = μ (Iio x) := by
    have hunion : Iic x = Iio x ∪ {x} := Iio_union_right.symm
    rw [hunion, measure_union (by simp) (measurableSet_singleton x),
      logisticMeasure_singleton 0 1 x, add_zero]
  have hIio : μ.real (Iio x) = Real.sigmoid x := by
    rw [measureReal_def, ← hIic_eq, TauCeti.Probability.logisticMeasure_Iic zero_lt_one 0 x]
    simp [ENNReal.toReal_ofReal (Real.sigmoid_nonneg x)]
  have hcompl : (Iio x)ᶜ = Ici x := compl_Iio
  rw [← hcompl, probReal_compl_eq_one_sub measurableSet_Iio, hIio,
    one_sub_sigmoid_eq_inv_one_add_exp]

private lemma logistic_strict_tail_real_eq (x : ℝ) :
    (TauCeti.Probability.logisticMeasure 0 1).real (Ioi x) = (1 + Real.exp x)⁻¹ := by
  let μ := TauCeti.Probability.logisticMeasure 0 1
  have hunion : Ici x = Ioi x ∪ {x} := by
    ext y; simp [le_iff_lt_or_eq, or_comm]
  have hmeas : μ (Ici x) = μ (Ioi x) := by
    rw [hunion, measure_union (by simp) (measurableSet_singleton x),
      logisticMeasure_singleton 0 1 x, add_zero]
  rw [measureReal_def, ← hmeas, ← measureReal_def, logistic_tail_real_eq]

/-- Exact logistic random-threshold representation of `achievabilityKernel`: for every
`ρ ∈ [0, 1]`, `achievabilityKernel m j ρ = ℙ[(-log ρ + log(1 - ρ)) + U ≥ j * log(2^m)]` for
`U ~ Logistic(0, 1)`. -/
theorem achievabilityKernel_eq_logistic_tail (m j : ℕ) {ρ : ℝ} (hρ : ρ ∈ Icc (0 : ℝ) 1) :
    achievabilityKernel m j ρ =
      (TauCeti.Probability.logisticMeasure 0 1).real
        {u : ℝ | (((j : ℝ) * Real.log ((2 : ℝ) ^ m) : ℝ) : EReal) ≤
          (erealNegLog ρ + erealLog (1 - ρ)) + (u : EReal)} := by
  let μ := TauCeti.Probability.logisticMeasure 0 1
  let _ : IsProbabilityMeasure μ :=
    TauCeti.Probability.isProbabilityMeasure_logisticMeasure zero_lt_one 0
  set J : ℝ := (j : ℝ) * Real.log ((2 : ℝ) ^ m) with hJ_def
  rcases eq_or_lt_of_le hρ.1 with rfl | hρ_pos
  · rw [achievabilityKernel_def]
    simp only [sub_zero, mul_zero, add_zero, div_one, erealNegLog_of_nonpos le_rfl,
      erealLog_of_pos zero_lt_one, Real.log_one, EReal.coe_zero, EReal.top_add_coe,
      le_top, Set.ofPred_true, probReal_univ]
  · rcases eq_or_lt_of_le hρ.2 with rfl | hρ_lt1
    · rw [achievabilityKernel_def]
      simp only [sub_self, zero_div, erealNegLog_of_pos zero_lt_one, Real.log_one,
        neg_zero, EReal.coe_zero, erealLog_of_nonpos le_rfl, zero_add, EReal.bot_add]
      have hempty :
          {u : ℝ | (((j : ℝ) * Real.log ((2 : ℝ) ^ m) : ℝ) : EReal) ≤ ⊥} = ∅ := by
        ext u
        exact iff_of_false (fun h ↦ EReal.coe_ne_bot _ (le_bot_iff.mp h)) (by simp)
      rw [hempty, measureReal_empty]
    · have h1ρ : 0 < 1 - ρ := sub_pos.mpr hρ_lt1
      let w : ℝ := -Real.log ρ + Real.log (1 - ρ)
      have hset :
          {u : ℝ | (J : EReal) ≤ (erealNegLog ρ + erealLog (1 - ρ)) + (u : EReal)} =
            Ici (J - w) := by
        ext u
        rw [erealNegLog_of_pos hρ_pos, erealLog_of_pos h1ρ, mem_ofPred_eq, mem_Ici]
        change (J : EReal) ≤ (-((Real.log ρ : ℝ) : EReal) + (Real.log (1 - ρ) : EReal)) +
            (u : EReal) ↔ J - w ≤ u
        rw [← EReal.coe_neg, ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff]
        exact ⟨fun h ↦ by dsimp [w]; linarith, fun h ↦ by dsimp [w] at h; linarith⟩
      rw [hset, logistic_tail_real_eq]
      have hexpJ : Real.exp J = (2 : ℝ) ^ (m * j) := by
        rw [hJ_def, Real.log_pow,
          show (j : ℝ) * ((m : ℝ) * Real.log 2) = ((m * j : ℕ) : ℝ) * Real.log 2 by
            push_cast; ring,
          ← Real.log_pow, Real.exp_log (by positivity)]
      have hexp_neg_w : Real.exp (-w) = ρ / (1 - ρ) := by
        have hw : -w = Real.log (ρ / (1 - ρ)) := by
          dsimp [w]; rw [Real.log_div hρ_pos.ne' h1ρ.ne']; ring
        rw [hw, Real.exp_log (div_pos hρ_pos h1ρ)]
      rw [sub_eq_add_neg, Real.exp_add, hexpJ, hexp_neg_w, achievabilityKernel_def]
      have hden1 : 0 < 1 + ((2 : ℝ) ^ (m * j) - 1) * ρ := by
        have : (1 : ℝ) ≤ (2 : ℝ) ^ (m * j) := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
        nlinarith
      have hden2 : 0 < 1 + (2 : ℝ) ^ (m * j) * (ρ / (1 - ρ)) := by positivity
      rw [inv_eq_one_div, div_eq_div_iff hden1.ne' hden2.ne']
      field_simp [h1ρ.ne']
      ring

private lemma achievabilityKernel_eq_logistic_strict_tail (m j : ℕ) {ρ : ℝ}
    (hρ : ρ ∈ Icc (0 : ℝ) 1) :
    achievabilityKernel m j ρ =
      (TauCeti.Probability.logisticMeasure 0 1).real
        {u : ℝ | (((j : ℝ) * Real.log ((2 : ℝ) ^ m) : ℝ) : EReal) <
          (erealNegLog ρ + erealLog (1 - ρ)) + (u : EReal)} := by
  let μ := TauCeti.Probability.logisticMeasure 0 1
  let _ : IsProbabilityMeasure μ :=
    TauCeti.Probability.isProbabilityMeasure_logisticMeasure zero_lt_one 0
  set J : ℝ := (j : ℝ) * Real.log ((2 : ℝ) ^ m)
  rw [achievabilityKernel_eq_logistic_tail m j hρ]
  rcases eq_or_lt_of_le hρ.1 with rfl | hρ_pos
  · congr 1
    ext u
    simp only [sub_zero, erealNegLog_of_nonpos le_rfl, erealLog_of_pos zero_lt_one, Real.log_one,
      EReal.coe_zero, add_zero, mem_ofPred_eq]
    have htop : (⊤ : EReal) + (u : EReal) = ⊤ := EReal.top_add_coe u
    rw [htop]
    exact ⟨fun _ ↦ EReal.coe_lt_top _, fun _ ↦ le_top⟩
  · rcases eq_or_lt_of_le hρ.2 with rfl | hρ_lt1
    · congr 1
      ext u
      simp only [sub_self, erealNegLog_of_pos zero_lt_one, Real.log_one, neg_zero,
        EReal.coe_zero, erealLog_of_nonpos le_rfl, zero_add, EReal.bot_add, mem_ofPred_eq]
      exact ⟨fun h ↦ absurd (le_bot_iff.mp h) (EReal.coe_ne_bot _), fun h ↦ absurd h not_lt_bot⟩
    · have h1ρ : 0 < 1 - ρ := sub_pos.mpr hρ_lt1
      let w : ℝ := -Real.log ρ + Real.log (1 - ρ)
      have hset_le :
          {u : ℝ | (J : EReal) ≤ (erealNegLog ρ + erealLog (1 - ρ)) + (u : EReal)} =
            Ici (J - w) := by
        ext u
        rw [erealNegLog_of_pos hρ_pos, erealLog_of_pos h1ρ, mem_ofPred_eq, mem_Ici]
        change (J : EReal) ≤ (-((Real.log ρ : ℝ) : EReal) + (Real.log (1 - ρ) : EReal)) +
            (u : EReal) ↔ J - w ≤ u
        rw [← EReal.coe_neg, ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff]
        exact ⟨fun h ↦ by dsimp [w]; linarith, fun h ↦ by dsimp [w] at h; linarith⟩
      have hset_lt :
          {u : ℝ | (J : EReal) < (erealNegLog ρ + erealLog (1 - ρ)) + (u : EReal)} =
            Ioi (J - w) := by
        ext u
        rw [erealNegLog_of_pos hρ_pos, erealLog_of_pos h1ρ, mem_ofPred_eq, mem_Ioi]
        change (J : EReal) < (-((Real.log ρ : ℝ) : EReal) + (Real.log (1 - ρ) : EReal)) +
            (u : EReal) ↔ J - w < u
        rw [← EReal.coe_neg, ← EReal.coe_add, ← EReal.coe_add, EReal.coe_lt_coe_iff]
        exact ⟨fun h ↦ by dsimp [w]; linarith, fun h ↦ by dsimp [w] at h; linarith⟩
      change μ.real _ = μ.real _
      rw [hset_le, hset_lt, logistic_tail_real_eq, logistic_strict_tail_real_eq]

/-! ### 2. Semi-asymptotic Poisson–binomial normal bound (Proposition 3) -/

private lemma abs_gaussianQ_sub_le (x y : ℝ) :
    |gaussianQ x - gaussianQ y| ≤ |x - y| := by
  have hdiff : ∀ t ∈ uIcc y x, DifferentiableAt ℝ gaussianQ t := fun t _ ↦
    (ProbabilityTheory.hasDerivAt_gaussianQ t).differentiableAt
  have hderiv_le : ∀ t ∈ uIcc y x, ‖deriv gaussianQ t‖ ≤ 1 := by
    intro t _
    rw [(ProbabilityTheory.hasDerivAt_gaussianQ t).deriv, norm_neg,
      ProbabilityTheory.gaussianPDFReal_def]
    simp only [NNReal.coe_one, mul_one, sub_zero, Real.norm_eq_abs]
    have h2pi : 1 ≤ √(2 * Real.pi) := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by linarith [Real.pi_gt_three])
    have hexp_le : Real.exp (-(t ^ 2) / 2) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg t])
    rw [abs_of_nonneg (by positivity)]
    calc (√(2 * Real.pi))⁻¹ * Real.exp (-(t ^ 2) / 2)
        ≤ 1 * 1 := mul_le_mul (inv_le_one_of_one_le₀ h2pi) hexp_le (by positivity) zero_le_one
      _ = 1 := one_mul 1
  have hmvt := Convex.norm_image_sub_le_of_norm_deriv_le hdiff hderiv_le
    (convex_uIcc y x) left_mem_uIcc right_mem_uIcc
  simpa only [Real.norm_eq_abs, one_mul] using hmvt

private lemma measurable_capLogOdds {k : ℕ} (hk : 1 ≤ k) (σ d : ℝ) :
    Measurable fun υ : ℝ ↦
      erealNegLog (sphericalCapProb k σ d υ) + erealLog (1 - sphericalCapProb k σ d υ) :=
  measurable_ereal_add_of_avoid
    (measurable_erealNegLog.comp (measurable_sphericalCapProb hk σ d))
    (measurable_erealLog.comp (measurable_const.sub (measurable_sphericalCapProb hk σ d)))
    (fun υ ↦ by
      rcases le_or_gt (sphericalCapProb k σ d υ) 0 with h0 | hpos
      · right
        have h1 : 0 < 1 - sphericalCapProb k σ d υ := by linarith
        rw [erealLog_of_pos h1]
        exact EReal.coe_ne_bot _
      · left
        rw [erealNegLog_of_pos hpos]
        exact EReal.coe_ne_top _)
    (fun _ ↦ Or.inl (erealNegLog_ne_bot _))

private lemma integral_fubini_ereal_tail
    {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {W : ℝ → EReal} (hW : Measurable W) (J : ℝ) :
    (∫ υ, ν.real {u : ℝ | (J : EReal) < W υ + (u : EReal)} ∂μ) =
      ∫ u, μ.real {υ : ℝ | (J : EReal) < W υ + (u : EReal)} ∂ν := by
  have hadd_meas : Measurable (fun q : ℝ × ℝ ↦ W q.1 + (q.2 : EReal)) :=
    measurable_ereal_add_of_avoid
      (hW.comp measurable_fst)
      (measurable_coe_real_ereal.comp measurable_snd)
      (fun _ ↦ Or.inr (EReal.coe_ne_bot _))
      (fun _ ↦ Or.inr (EReal.coe_ne_top _))
  let E : Set (ℝ × ℝ) := {q | (J : EReal) < W q.1 + (q.2 : EReal)}
  have hE_meas : MeasurableSet E := measurableSet_lt measurable_const hadd_meas
  let indE : ℝ × ℝ → ℝ := E.indicator 1
  have hindE_int : Integrable indE (μ.prod ν) := by
    refine Integrable.of_bound (measurable_const.indicator hE_meas).aestronglyMeasurable 1
      (ae_of_all _ fun q ↦ ?_)
    by_cases hq : q ∈ E <;> simp [indE, hq]
  have h1 :
      (∫ p, indE p ∂(μ.prod ν)) =
        ∫ υ, ν.real {u : ℝ | (J : EReal) < W υ + (u : EReal)} ∂μ := by
    rw [integral_prod indE hindE_int]
    refine integral_congr_ae (ae_of_all _ fun υ ↦ ?_)
    have hslice : (fun u : ℝ ↦ indE (υ, u)) =
        {u : ℝ | (J : EReal) < W υ + (u : EReal)}.indicator 1 := by
      ext u; by_cases hu : (J : EReal) < W υ + (u : EReal) <;> simp [indE, E, hu]
    have hm_slice : MeasurableSet {u : ℝ | (J : EReal) < W υ + (u : EReal)} :=
      measurableSet_lt measurable_const <|
        measurable_ereal_add_of_avoid measurable_const measurable_coe_real_ereal
          (fun _ ↦ Or.inr (EReal.coe_ne_bot _)) (fun _ ↦ Or.inr (EReal.coe_ne_top _))
    change (∫ u, indE (υ, u) ∂ν) = _
    rw [hslice, integral_indicator_one hm_slice]
  have h2 :
      (∫ p, indE p ∂(μ.prod ν)) =
        ∫ u, μ.real {υ : ℝ | (J : EReal) < W υ + (u : EReal)} ∂ν := by
    rw [integral_prod_symm indE hindE_int]
    refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
    have hslice : (fun υ : ℝ ↦ indE (υ, u)) =
        {υ : ℝ | (J : EReal) < W υ + (u : EReal)}.indicator 1 := by
      ext υ; by_cases hυ : (J : EReal) < W υ + (u : EReal) <;> simp [indE, E, hυ]
    have hm_slice : MeasurableSet {υ : ℝ | (J : EReal) < W υ + (u : EReal)} :=
      measurableSet_lt measurable_const <|
        measurable_ereal_add_of_avoid hW measurable_const
          (fun _ ↦ Or.inr (EReal.coe_ne_bot _)) (fun _ ↦ Or.inr (EReal.coe_ne_top _))
    change (∫ υ, indE (υ, u) ∂μ) = _
    rw [hslice, integral_indicator_one hm_slice]
  exact h1.symm.trans h2

private lemma integral_achievabilityKernel_eq_logistic_fubini
    {k : ℕ} (hk : 1 ≤ k) {σ : ℝ} (hσ : 0 < σ) (d : ℝ) (m j : ℕ) :
    (∫ υ in Ioi (0 : ℝ),
        sourceEnergyPDF k υ * achievabilityKernel m j (sphericalCapProb k σ d υ)) =
      ∫ u,
        (normalizedChiSquaredMeasure k).real
          {υ | (((j : ℝ) * Real.log ((2 : ℝ) ^ m) : ℝ) : EReal) <
            (erealNegLog (sphericalCapProb k σ d υ) +
              erealLog (1 - sphericalCapProb k σ d υ)) + (u : EReal)}
        ∂TauCeti.Probability.logisticMeasure 0 1 := by
  let _ : IsProbabilityMeasure (normalizedChiSquaredMeasure k) :=
    isProbabilityMeasure_normalizedChiSquaredMeasure hk
  let _ : IsProbabilityMeasure (TauCeti.Probability.logisticMeasure 0 1) :=
    TauCeti.Probability.isProbabilityMeasure_logisticMeasure zero_lt_one 0
  have hkern_meas : Measurable fun υ : ℝ ↦ achievabilityKernel m j (sphericalCapProb k σ d υ) :=
    (by rw [funext (achievabilityKernel_def m j)]; fun_prop :
      Measurable (achievabilityKernel m j)).comp (measurable_sphericalCapProb hk σ d)
  have hkern_bdd : ∃ M, ∀ υ > 0, |achievabilityKernel m j (sphericalCapProb k σ d υ)| ≤ M := by
    refine ⟨1, fun υ _ ↦ ?_⟩
    have hρ := sphericalCapProb_mem_Icc k σ d υ
    have hM : (1 : ℝ) ≤ (2 : ℝ) ^ (m * j) := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
    rw [achievabilityKernel_def, abs_of_nonneg (div_nonneg (by linarith [hρ.2])
      (by nlinarith [hρ.1]))]
    exact (div_le_one (by nlinarith [hρ.1])).mpr (by nlinarith [hρ.1])
  rw [← integral_comp_normalizedSourceEnergy hk hσ hkern_meas hkern_bdd]
  have hmap := (hasLaw_normalizedSourceEnergy (k := k) hk hσ.ne').map_eq
  have hint_map :
      (∫ s, achievabilityKernel m j (sphericalCapProb k σ d (normalizedSourceEnergy σ s))
          ∂gaussianSourceMeasure k σ) =
        ∫ υ, achievabilityKernel m j (sphericalCapProb k σ d υ)
          ∂normalizedChiSquaredMeasure k := by
    rw [← hmap, integral_map (measurable_normalizedSourceEnergy k σ).aemeasurable
      hkern_meas.aestronglyMeasurable]
  have hlogistic_eq :
      (∫ υ, achievabilityKernel m j (sphericalCapProb k σ d υ) ∂normalizedChiSquaredMeasure k) =
        ∫ υ, (TauCeti.Probability.logisticMeasure 0 1).real
            {u : ℝ | (((j : ℝ) * Real.log ((2 : ℝ) ^ m) : ℝ) : EReal) <
              (erealNegLog (sphericalCapProb k σ d υ) +
                erealLog (1 - sphericalCapProb k σ d υ)) + (u : EReal)}
          ∂normalizedChiSquaredMeasure k := by
    refine integral_congr_ae (ae_of_all _ fun υ ↦ ?_)
    exact achievabilityKernel_eq_logistic_strict_tail m j (sphericalCapProb_mem_Icc k σ d υ)
  rw [hint_map, hlogistic_eq]
  exact integral_fubini_ereal_tail (measurable_capLogOdds hk σ d) ((j : ℝ) * Real.log ((2 : ℝ) ^ m))

private lemma abs_logistic_smoothed_tail_sub_le
    {k : ℕ} (hk : 1 ≤ k) {W : ℝ → EReal} (hW : Measurable W)
    {bk C_cor : ℝ}
    (hclt : ∀ w : ℝ,
      |(normalizedChiSquaredMeasure k).real
          {υ | erealCenterScale (W υ) bk (√((k : ℝ) / 2)) ≤ (w : EReal)} -
        cdf (gaussianReal 0 1) w| ≤ C_cor / √(k : ℝ))
    (J : ℝ) :
    |(∫ u, (normalizedChiSquaredMeasure k).real {υ | (J : EReal) < W υ + (u : EReal)}
        ∂TauCeti.Probability.logisticMeasure 0 1) -
      gaussianQ ((J - bk) / √((k : ℝ) / 2))| ≤
      (C_cor + 2 * √2 * Real.log 2) / √(k : ℝ) := by
  let _ : IsProbabilityMeasure (normalizedChiSquaredMeasure k) :=
    isProbabilityMeasure_normalizedChiSquaredMeasure hk
  let _ : IsProbabilityMeasure (TauCeti.Probability.logisticMeasure 0 1) :=
    TauCeti.Probability.isProbabilityMeasure_logisticMeasure zero_lt_one 0
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  set sk : ℝ := √((k : ℝ) / 2) with hsk_def
  have hsk_pos : 0 < sk := Real.sqrt_pos.mpr (by positivity)
  set xj : ℝ := (J - bk) / sk
  have hpt_u : ∀ u : ℝ,
      |(normalizedChiSquaredMeasure k).real {υ | (J : EReal) < W υ + (u : EReal)} -
          gaussianQ xj| ≤
        C_cor / √(k : ℝ) + (√2 / √(k : ℝ)) * |u| := by
    intro u
    let wu : ℝ := (J - u - bk) / sk
    have hset_compl :
        {υ : ℝ | (J : EReal) < W υ + (u : EReal)} =
          ({υ : ℝ | erealCenterScale (W υ) bk sk ≤ (wu : EReal)})ᶜ := by
      ext υ
      have hle_iff :
          erealCenterScale (W υ) bk sk ≤ (wu : EReal) ↔ W υ + (u : EReal) ≤ (J : EReal) := by
        rw [erealCenterScale_le_coe_iff hsk_pos,
          show bk + sk * wu = J - u by
            dsimp [wu]; rw [mul_div_cancel₀ _ hsk_pos.ne']; ring]
        cases hWυ : W υ with
        | bot => simp [EReal.bot_add]
        | top =>
          rw [EReal.top_add_coe]
          exact iff_of_false (fun h ↦ EReal.coe_ne_top _ (top_le_iff.mp h))
            (fun h ↦ EReal.coe_ne_top _ (top_le_iff.mp h))
        | coe r =>
          rw [← EReal.coe_add, EReal.coe_le_coe_iff, EReal.coe_le_coe_iff]
          exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
      simp only [mem_compl_iff, mem_ofPred_eq]
      rw [hle_iff, not_le]
    have hm_le : MeasurableSet {υ : ℝ | erealCenterScale (W υ) bk sk ≤ (wu : EReal)} :=
      ((measurable_erealCenterScale bk sk).comp hW) measurableSet_Iic
    have hprob_compl :
        (normalizedChiSquaredMeasure k).real {υ | (J : EReal) < W υ + (u : EReal)} =
          1 - (normalizedChiSquaredMeasure k).real
            {υ | erealCenterScale (W υ) bk sk ≤ (wu : EReal)} := by
      rw [hset_compl, probReal_compl_eq_one_sub hm_le]
    have herr1 :
        |(normalizedChiSquaredMeasure k).real {υ | (J : EReal) < W υ + (u : EReal)} -
            gaussianQ wu| ≤ C_cor / √(k : ℝ) := by
      rw [hprob_compl, ProbabilityTheory.gaussianQ_eq_one_sub_cdf,
        show (1 - (normalizedChiSquaredMeasure k).real
              {υ | erealCenterScale (W υ) bk sk ≤ (wu : EReal)}) -
            (1 - cdf (gaussianReal 0 1) wu) =
          -((normalizedChiSquaredMeasure k).real
              {υ | erealCenterScale (W υ) bk sk ≤ (wu : EReal)} -
            cdf (gaussianReal 0 1) wu) by ring,
        abs_neg]
      exact hclt wu
    have herr2 : |gaussianQ wu - gaussianQ xj| ≤ (√2 / √(k : ℝ)) * |u| := by
      refine (abs_gaussianQ_sub_le wu xj).trans_eq ?_
      have hdiff_w : wu - xj = -(u / sk) := by dsimp [wu, xj]; ring
      have hsk_eq : sk = √(k : ℝ) / √2 := by rw [hsk_def, Real.sqrt_div hk_pos.le]
      rw [hdiff_w, abs_neg, abs_div, abs_of_pos hsk_pos, hsk_eq]
      field_simp [(Real.sqrt_pos.mpr hk_pos).ne']
    calc |(normalizedChiSquaredMeasure k).real {υ | (J : EReal) < W υ + (u : EReal)} -
            gaussianQ xj|
        ≤ |(normalizedChiSquaredMeasure k).real {υ | (J : EReal) < W υ + (u : EReal)} -
              gaussianQ wu| +
            |gaussianQ wu - gaussianQ xj| := abs_sub_le _ _ _
      _ ≤ C_cor / √(k : ℝ) + (√2 / √(k : ℝ)) * |u| := add_le_add herr1 herr2
  have hadd_meas : Measurable (fun q : ℝ × ℝ ↦ W q.1 + (q.2 : EReal)) :=
    measurable_ereal_add_of_avoid
      (hW.comp measurable_fst)
      (measurable_coe_real_ereal.comp measurable_snd)
      (fun _ ↦ Or.inr (EReal.coe_ne_bot _))
      (fun _ ↦ Or.inr (EReal.coe_ne_top _))
  have hE_meas : MeasurableSet {q : ℝ × ℝ | (J : EReal) < W q.1 + (q.2 : EReal)} :=
    measurableSet_lt measurable_const hadd_meas
  let indE : ℝ × ℝ → ℝ := {q : ℝ × ℝ | (J : EReal) < W q.1 + (q.2 : EReal)}.indicator 1
  have hindE_int : Integrable indE
      ((normalizedChiSquaredMeasure k).prod (TauCeti.Probability.logisticMeasure 0 1)) := by
    refine Integrable.of_bound (measurable_const.indicator hE_meas).aestronglyMeasurable 1
      (ae_of_all _ fun q ↦ ?_)
    by_cases hq : (J : EReal) < W q.1 + (q.2 : EReal) <;> simp [indE, hq]
  have hslice_int : Integrable
      (fun u : ℝ ↦ (normalizedChiSquaredMeasure k).real {υ | (J : EReal) < W υ + (u : EReal)})
      (TauCeti.Probability.logisticMeasure 0 1) := by
    refine hindE_int.integral_prod_right.congr (ae_of_all _ fun u ↦ ?_)
    have hslice : (fun υ : ℝ ↦ indE (υ, u)) =
        {υ : ℝ | (J : EReal) < W υ + (u : EReal)}.indicator 1 := by
      ext υ; by_cases hυ : (J : EReal) < W υ + (u : EReal) <;> simp [indE, hυ]
    have hm_slice : MeasurableSet {υ : ℝ | (J : EReal) < W υ + (u : EReal)} :=
      hE_meas.preimage (measurable_id.prodMk measurable_const)
    change (∫ υ, indE (υ, u) ∂normalizedChiSquaredMeasure k) = _
    rw [hslice, integral_indicator_one hm_slice]
  have hconst_eq : gaussianQ xj =
      ∫ _ : ℝ, gaussianQ xj ∂TauCeti.Probability.logisticMeasure 0 1 := by
    rw [integral_const, probReal_univ, one_smul]
  have hrhs_int : Integrable (fun u : ℝ ↦ C_cor / √(k : ℝ) + (√2 / √(k : ℝ)) * |u|)
      (TauCeti.Probability.logisticMeasure 0 1) :=
    (integrable_const _).add (integrable_abs_logisticMeasure_zero_one.const_mul _)
  calc |(∫ u, (normalizedChiSquaredMeasure k).real {υ | (J : EReal) < W υ + (u : EReal)}
          ∂TauCeti.Probability.logisticMeasure 0 1) - gaussianQ xj|
      = |∫ u, ((normalizedChiSquaredMeasure k).real {υ | (J : EReal) < W υ + (u : EReal)} -
            gaussianQ xj) ∂TauCeti.Probability.logisticMeasure 0 1| := by
        rw [integral_sub hslice_int (integrable_const _), ← hconst_eq]
    _ ≤ ∫ u, |(normalizedChiSquaredMeasure k).real {υ | (J : EReal) < W υ + (u : EReal)} -
          gaussianQ xj| ∂TauCeti.Probability.logisticMeasure 0 1 :=
        abs_integral_le_integral_abs
    _ ≤ ∫ u, (C_cor / √(k : ℝ) + (√2 / √(k : ℝ)) * |u|)
          ∂TauCeti.Probability.logisticMeasure 0 1 :=
        integral_mono (hslice_int.sub (integrable_const _)).norm hrhs_int hpt_u
    _ = C_cor / √(k : ℝ) + (√2 / √(k : ℝ)) * (2 * Real.log 2) := by
        rw [integral_add (integrable_const _)
          (integrable_abs_logisticMeasure_zero_one.const_mul _),
          integral_const, probReal_univ, one_smul, integral_const_mul,
          integral_abs_logisticMeasure_zero_one]
    _ = (C_cor + 2 * √2 * Real.log 2) / √(k : ℝ) := by ring

/-- Two-sided $O(k^{-1/2})$ channel-uniform Poisson–binomial normal approximation of
`nonasymptoticAchievabilityBound`: for every `δ ∈ (0, 1)`, there exist `k₀ ≥ 1` and `K > 0`
depending only on `δ` such that for all `σ > 0`, `d ∈ (0, σ^2)` with `d / σ^2 = δ`, all `m, n : ℕ`,
`p : Fin n → [0, 1]`, and `k ≥ k₀`, `nonasymptoticAchievabilityBound` is within `K / √k` of the
Poisson–binomial `gaussianQ`-tail sum. -/
theorem abs_nonasymptoticAchievabilityBound_sub_poisson_binomial_le
    {δ : ℝ} (hδ : δ ∈ Ioo (0 : ℝ) 1) :
    ∃ k₀ ≥ 1, ∃ K > 0,
      ∀ {σ d : ℝ}, 0 < σ → d ∈ Ioo (0 : ℝ) (σ ^ 2) → d / σ ^ 2 = δ →
        ∀ (m n : ℕ) {p : Fin n → ℝ}, (∀ i, p i ∈ Icc (0 : ℝ) 1) →
          ∀ {k : ℕ}, k₀ ≤ k →
            |nonasymptoticAchievabilityBound m n k p σ d -
                ∑ j ∈ Finset.range (n + 1),
                  erasureCountPMF p j *
                    gaussianQ
                      (((j : ℝ) * Real.log ((2 : ℝ) ^ m) -
                          (k : ℝ) * gaussianRateDistortion σ d -
                          (1 / 2 : ℝ) * Real.log (k : ℝ)) /
                        √((k : ℝ) / 2))| ≤ K / √(k : ℝ) := by
  obtain ⟨η_dec, hη_dec, C_dec, hC_dec, γ_dec, hγ_dec, hdec⟩ := sphericalCapProb_local_exp_decay hδ
  let k₁ : ℕ := max 2 (Nat.ceil (max 0 (Real.log (2 * C_dec)) / γ_dec))
  have hk₁_ge2 : 2 ≤ k₁ := le_max_left _ _
  have hk₁_ge1 : 1 ≤ k₁ := by omega
  have hlog2_nonneg : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  obtain ⟨C_cor, hC_cor, k₀, hk₀_ge_k₁, hchi⟩ :=
    spherical_cap_normal_approximation_chiSquared hδ
      ⟨hη_dec.1, hη_dec.2.trans (by norm_num)⟩ hk₁_ge1 hlog2_nonneg
  let K : ℝ := C_cor + 2 * √2 * Real.log 2
  have hK_pos : 0 < K := by
    dsimp [K]
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
    positivity
  refine ⟨k₀, hk₁_ge1.trans hk₀_ge_k₁, K, hK_pos, ?_⟩
  intro σ d hσ hd hdδ m n p hp k hk
  have hk_ge_k₁ : k₁ ≤ k := hk₀_ge_k₁.trans hk
  have hk1 : 1 ≤ k := hk₁_ge1.trans hk_ge_k₁
  let ξ : ℕ → ℝ → EReal := fun l υ ↦ erealLog (1 - sphericalCapProb l σ d υ)
  have hξ_meas : ∀ l ≥ k₁, Measurable ((Ioi (0 : ℝ)).domRestrict (ξ l)) := fun l hl ↦
    (measurable_erealLog.comp
      (measurable_const.sub (measurable_sphericalCapProb (hk₁_ge1.trans hl) σ d))).comp
      measurable_subtype_coe
  have hwd : ∀ l ≥ 1, ∀ υ > 0, sphericalCapProb l σ d υ = 0 → ξ l υ ≠ ⊥ := by
    intro l _ υ _ hρ0
    dsimp [ξ]
    rw [hρ0, sub_zero, erealLog_of_pos zero_lt_one]
    exact EReal.coe_ne_bot _
  have hξ_loc :
      ∀ l ≥ k₁, ∀ υ : ℝ, |υ - 1| ≤ η_dec → ∃ y : ℝ, ξ l υ = (y : EReal) ∧ |y| ≤ Real.log 2 := by
    intro l hl υ hυ
    have hl2 : 2 ≤ l := hk₁_ge2.trans hl
    have hυ_Icc : υ ∈ Icc (1 - η_dec) (1 + η_dec) :=
      ⟨by linarith [(abs_le.mp hυ).1], by linarith [(abs_le.mp hυ).2]⟩
    obtain ⟨_, hρ_up⟩ := hdec hσ hd hdδ hl2 hυ_Icc
    have hexp_half : C_dec * Real.exp (-γ_dec * (l : ℝ)) ≤ 1 / 2 := by
      have hl_ceil : (Nat.ceil (max 0 (Real.log (2 * C_dec)) / γ_dec) : ℝ) ≤ (l : ℝ) := by
        exact_mod_cast ((le_max_right 2 _).trans hl)
      have hmul : Real.log (2 * C_dec) ≤ γ_dec * (l : ℝ) := by
        calc Real.log (2 * C_dec)
            ≤ max 0 (Real.log (2 * C_dec)) := le_max_right _ _
          _ = (max 0 (Real.log (2 * C_dec)) / γ_dec) * γ_dec :=
              (div_mul_cancel₀ _ hγ_dec.ne').symm
          _ ≤ (l : ℝ) * γ_dec :=
              mul_le_mul_of_nonneg_right ((Nat.le_ceil _).trans hl_ceil) hγ_dec.le
          _ = γ_dec * (l : ℝ) := mul_comm _ _
      have hexp_le : Real.exp (-γ_dec * (l : ℝ)) ≤ (2 * C_dec)⁻¹ := by
        rw [← Real.exp_log (by positivity : 0 < 2 * C_dec), ← Real.exp_neg]
        exact Real.exp_le_exp.mpr (by linarith)
      calc C_dec * Real.exp (-γ_dec * (l : ℝ))
          ≤ C_dec * (2 * C_dec)⁻¹ := mul_le_mul_of_nonneg_left hexp_le hC_dec.le
        _ = 1 / 2 := by field_simp [hC_dec.ne']
    have hρ_half : sphericalCapProb l σ d υ ≤ 1 / 2 := hρ_up.trans hexp_half
    have h1ρ_pos : 0 < 1 - sphericalCapProb l σ d υ := by linarith
    refine ⟨Real.log (1 - sphericalCapProb l σ d υ), ?_, ?_⟩
    · dsimp [ξ]; rw [erealLog_of_pos h1ρ_pos]
    · have hlow : -Real.log 2 ≤ Real.log (1 - sphericalCapProb l σ d υ) := by
        rw [show -Real.log 2 = Real.log (1 / 2 : ℝ) by rw [one_div, Real.log_inv]]
        exact Real.log_le_log (by norm_num) (by linarith)
      have hhigh : Real.log (1 - sphericalCapProb l σ d υ) ≤ 0 :=
        Real.log_nonpos h1ρ_pos.le (by linarith [sphericalCapProb_nonneg l σ d υ])
      exact abs_le.mpr ⟨hlow, hhigh.trans hlog2_nonneg⟩
  have hclt_k := hchi hσ hd hdδ ξ hξ_meas hwd hξ_loc k hk
  let bk : ℝ := (k : ℝ) * gaussianRateDistortion σ d + (1 / 2 : ℝ) * Real.log (k : ℝ)
  have hterm_err : ∀ j : ℕ,
      |(∫ υ in Ioi (0 : ℝ),
          sourceEnergyPDF k υ * achievabilityKernel m j (sphericalCapProb k σ d υ)) -
        gaussianQ
          (((j : ℝ) * Real.log ((2 : ℝ) ^ m) - (k : ℝ) * gaussianRateDistortion σ d -
              (1 / 2 : ℝ) * Real.log (k : ℝ)) / √((k : ℝ) / 2))| ≤ K / √(k : ℝ) := by
    intro j
    rw [integral_achievabilityKernel_eq_logistic_fubini hk1 hσ d m j,
      show (j : ℝ) * Real.log ((2 : ℝ) ^ m) - (k : ℝ) * gaussianRateDistortion σ d -
          (1 / 2 : ℝ) * Real.log (k : ℝ) =
        (j : ℝ) * Real.log ((2 : ℝ) ^ m) - bk by dsimp [bk]; ring]
    exact abs_logistic_smoothed_tail_sub_le hk1 (measurable_capLogOdds hk1 σ d) hclt_k
      ((j : ℝ) * Real.log ((2 : ℝ) ^ m))
  rw [nonasymptoticAchievabilityBound_def, ← Finset.sum_sub_distrib]
  calc |∑ j ∈ Finset.range (n + 1),
          (erasureCountPMF p j *
              (∫ υ in Ioi (0 : ℝ),
                sourceEnergyPDF k υ * achievabilityKernel m j (sphericalCapProb k σ d υ)) -
            erasureCountPMF p j *
              gaussianQ
                (((j : ℝ) * Real.log ((2 : ℝ) ^ m) - (k : ℝ) * gaussianRateDistortion σ d -
                    (1 / 2 : ℝ) * Real.log (k : ℝ)) / √((k : ℝ) / 2)))|
      ≤ ∑ j ∈ Finset.range (n + 1),
          |erasureCountPMF p j *
              ((∫ υ in Ioi (0 : ℝ),
                  sourceEnergyPDF k υ * achievabilityKernel m j (sphericalCapProb k σ d υ)) -
                gaussianQ
                  (((j : ℝ) * Real.log ((2 : ℝ) ^ m) - (k : ℝ) * gaussianRateDistortion σ d -
                      (1 / 2 : ℝ) * Real.log (k : ℝ)) / √((k : ℝ) / 2)))| := by
        simp_rw [← mul_sub]
        exact Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j ∈ Finset.range (n + 1), erasureCountPMF p j * (K / √(k : ℝ)) := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        rw [abs_mul, abs_of_nonneg (erasureCountPMF_nonneg hp j)]
        exact mul_le_mul_of_nonneg_left (hterm_err j) (erasureCountPMF_nonneg hp j)
    _ = (∑ j ∈ Finset.range (n + 1), erasureCountPMF p j) * (K / √(k : ℝ)) :=
        (Finset.sum_mul _ _ _).symm
    _ = K / √(k : ℝ) := by rw [sum_erasureCountPMF, one_mul]

/-- Channel-uniform `δ`-parametrized Poisson–binomial normal bound: `(k₀, K)` depend only on
`δ = d / σ^2` and upper bound `nonasymptoticAchievabilityBound` across all `(σ, d)` with
`d / σ^2 = δ`, all `m, n : ℕ`, and all `p : Fin n → [0, 1]`. -/
theorem semi_asymptotic_poisson_binomial_bound_of_delta {δ : ℝ} (hδ : δ ∈ Ioo (0 : ℝ) 1) :
    ∃ k₀ ≥ 1, ∃ K > 0,
      ∀ {σ d : ℝ}, 0 < σ → d ∈ Ioo (0 : ℝ) (σ ^ 2) → d / σ ^ 2 = δ →
        ∀ (m n : ℕ) {p : Fin n → ℝ}, (∀ i, p i ∈ Icc (0 : ℝ) 1) →
          ∀ {k : ℕ}, k₀ ≤ k →
            nonasymptoticAchievabilityBound m n k p σ d ≤
              K / √(k : ℝ) +
                ∑ j ∈ Finset.range (n + 1),
                  erasureCountPMF p j *
                    gaussianQ
                      (((j : ℝ) * Real.log ((2 : ℝ) ^ m) -
                          (k : ℝ) * gaussianRateDistortion σ d -
                          (1 / 2 : ℝ) * Real.log (k : ℝ)) /
                        √((k : ℝ) / 2)) := by
  obtain ⟨k₀, hk₀, K, hK, habs⟩ := abs_nonasymptoticAchievabilityBound_sub_poisson_binomial_le hδ
  refine ⟨k₀, hk₀, K, hK, fun {σ d} hσ hd hdδ m n {p} hp {k} hk ↦ ?_⟩
  linarith [(abs_le.mp (habs hσ hd hdδ m n hp hk)).2]

/-- Semi-asymptotic Poisson–binomial normal bound: for fixed `σ > 0` and `d ∈ (0, σ^2)`, there
exist `k₀ ≥ 1` and `K > 0` (depending only on `d / σ^2`) upper-bounding
`nonasymptoticAchievabilityBound` by `K / √k` plus the Poisson–binomial `gaussianQ`-tail mixture.
-/
theorem semi_asymptotic_poisson_binomial_bound {σ d : ℝ} (hσ : 0 < σ)
    (hd : d ∈ Ioo (0 : ℝ) (σ ^ 2)) :
    ∃ k₀ ≥ 1, ∃ K > 0,
      ∀ (m n : ℕ) {p : Fin n → ℝ}, (∀ i, p i ∈ Icc (0 : ℝ) 1) →
        ∀ {k : ℕ}, k₀ ≤ k →
          nonasymptoticAchievabilityBound m n k p σ d ≤
            K / √(k : ℝ) +
              ∑ j ∈ Finset.range (n + 1),
                erasureCountPMF p j *
                  gaussianQ
                    (((j : ℝ) * Real.log ((2 : ℝ) ^ m) -
                        (k : ℝ) * gaussianRateDistortion σ d -
                        (1 / 2 : ℝ) * Real.log (k : ℝ)) /
                      √((k : ℝ) / 2)) := by
  have hδ : d / σ ^ 2 ∈ Ioo (0 : ℝ) 1 :=
    ⟨div_pos hd.1 (sq_pos_of_pos hσ), (div_lt_one (sq_pos_of_pos hσ)).mpr hd.2⟩
  obtain ⟨k₀, hk₀, K, hK, hbound⟩ := semi_asymptotic_poisson_binomial_bound_of_delta hδ
  exact ⟨k₀, hk₀, K, hK, fun m n {p} hp {k} hk ↦ hbound hσ hd rfl m n hp hk⟩

/-- Operational Poisson–binomial semi-asymptotic achievability: for fixed `σ > 0` and
`d ∈ (0, σ^2)`, there exist `k₀ ≥ 1` and `K > 0` (depending only on `d / σ^2`) such that whenever
`ε` exceeds the Poisson–binomial `gaussianQ`-tail mixture plus `K / √k`, both deterministic and
randomized $(d, \epsilon, n, k)$ source–channel codes exist. -/
theorem exists_jscc_code_of_poisson_binomial_normal.{u} {σ d : ℝ} (hσ : 0 < σ)
    (hd : d ∈ Ioo (0 : ℝ) (σ ^ 2)) :
    ∃ k₀ ≥ 1, ∃ K > 0,
      ∀ (m n : ℕ) {p : Fin n → ℝ}, (∀ i, p i ∈ Icc (0 : ℝ) 1) →
        ∀ {k : ℕ}, k₀ ≤ k → ∀ {ε : ℝ},
          K / √(k : ℝ) +
              (∑ j ∈ Finset.range (n + 1),
                erasureCountPMF p j *
                  gaussianQ
                    (((j : ℝ) * Real.log ((2 : ℝ) ^ m) -
                        (k : ℝ) * gaussianRateDistortion σ d -
                        (1 / 2 : ℝ) * Real.log (k : ℝ)) /
                      √((k : ℝ) / 2))) ≤ ε →
            ExistsDeterministicJSCCCode m n k p σ d ε ∧
              ExistsJSCCCode.{u} m n k p σ d ε := by
  obtain ⟨k₀, hk₀, K, hK, hbound⟩ := semi_asymptotic_poisson_binomial_bound hσ hd
  refine ⟨k₀, hk₀, K, hK, fun m n {p} hp {k} hk {ε} hε ↦ ?_⟩
  have hdet := exists_jscc_code_of_nonasymptoticAchievabilityBound
    (hk₀.trans hk) hσ hd hp ((hbound m n hp hk).trans hε)
  exact ⟨hdet, hdet.existsJSCCCode.{u}⟩

/-! ### 3. Single-Gaussian-tail normal approximation (Proposition 4) -/

/-- Two-sided $O(k^{-1/2})$ channel-uniform normal approximation of
`nonasymptoticAchievabilityBound`: for every `δ ∈ (0, 1)` and `m : ℕ`, there exist `k₀ ≥ 1` and
`D > 0` depending only on `(δ, m)` such that for all `σ > 0`, `d ∈ (0, σ^2)` with `d / σ^2 = δ`,
all `n : ℕ`, `p : Fin n → [0, 1]`, and `k ≥ k₀`, `nonasymptoticAchievabilityBound` is within
`D / √k` of
`gaussianQ ((blecMean m n p - k * R(d) - (1/2) * log k) / combinedStdDev m n k p)`. -/
theorem abs_nonasymptoticAchievabilityBound_sub_normal_le
    {δ : ℝ} (hδ : δ ∈ Ioo (0 : ℝ) 1) (m : ℕ) :
    ∃ k₀ ≥ 1, ∃ D > 0,
      ∀ {σ d : ℝ}, 0 < σ → d ∈ Ioo (0 : ℝ) (σ ^ 2) → d / σ ^ 2 = δ →
        ∀ (n : ℕ) {p : Fin n → ℝ}, (∀ i, p i ∈ Icc (0 : ℝ) 1) →
          ∀ {k : ℕ}, k₀ ≤ k →
            |nonasymptoticAchievabilityBound m n k p σ d -
                gaussianQ
                  ((blecMean m n p - (k : ℝ) * gaussianRateDistortion σ d -
                      (1 / 2 : ℝ) * Real.log (k : ℝ)) /
                    combinedStdDev m n k p)| ≤ D / √(k : ℝ) := by
  obtain ⟨k₀, hk₀, K, hK, habs_pb⟩ :=
    abs_nonasymptoticAchievabilityBound_sub_poisson_binomial_le hδ
  obtain ⟨C_SM, hC_SM, hsm⟩ := exists_gaussian_smoothed_uniform_error
  let D : ℝ := K + C_SM * Real.log ((2 : ℝ) ^ m)
  have hlog2m : 0 ≤ Real.log ((2 : ℝ) ^ m) :=
    Real.log_nonneg (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2))
  have hD_pos : 0 < D := add_pos_of_pos_of_nonneg hK (mul_nonneg hC_SM.le hlog2m)
  refine ⟨k₀, hk₀, D, hD_pos, fun {σ d} hσ hd hdδ n {p} hp {k} hk ↦ ?_⟩
  let bk : ℝ := (k : ℝ) * gaussianRateDistortion σ d + (1 / 2 : ℝ) * Real.log (k : ℝ)
  have h1 := habs_pb hσ hd hdδ m n hp hk
  have h2 := hsm m n k (hk₀.trans hk) p hp bk
  have hrew : ∀ x : ℝ, x - (k : ℝ) * gaussianRateDistortion σ d - (1 / 2 : ℝ) * Real.log (k : ℝ) =
      x - bk := fun x ↦ by dsimp [bk]; ring
  simp_rw [hrew] at h1 ⊢
  calc |nonasymptoticAchievabilityBound m n k p σ d -
          gaussianQ ((blecMean m n p - bk) / combinedStdDev m n k p)|
      ≤ |nonasymptoticAchievabilityBound m n k p σ d -
            ∑ j ∈ Finset.range (n + 1),
              erasureCountPMF p j *
                gaussianQ (((j : ℝ) * Real.log ((2 : ℝ) ^ m) - bk) / √((k : ℝ) / 2))| +
          |(∑ j ∈ Finset.range (n + 1),
              erasureCountPMF p j *
                gaussianQ (((j : ℝ) * Real.log ((2 : ℝ) ^ m) - bk) / √((k : ℝ) / 2))) -
            gaussianQ ((blecMean m n p - bk) / combinedStdDev m n k p)| := abs_sub_le _ _ _
    _ ≤ K / √(k : ℝ) + C_SM * Real.log ((2 : ℝ) ^ m) / √(k : ℝ) := add_le_add h1 h2
    _ = D / √(k : ℝ) := by dsimp [D]; ring

/-- Channel-uniform `(δ, m)`-parametrized single-normal-tail bound: `(k₀, D)` depend only on
`δ = d / σ^2` and `m`. -/
theorem semi_asymptotic_normal_bound_of_delta {δ : ℝ} (hδ : δ ∈ Ioo (0 : ℝ) 1) (m : ℕ) :
    ∃ k₀ ≥ 1, ∃ D > 0,
      ∀ {σ d : ℝ}, 0 < σ → d ∈ Ioo (0 : ℝ) (σ ^ 2) → d / σ ^ 2 = δ →
        ∀ (n : ℕ) {p : Fin n → ℝ}, (∀ i, p i ∈ Icc (0 : ℝ) 1) →
          ∀ {k : ℕ}, k₀ ≤ k →
            nonasymptoticAchievabilityBound m n k p σ d ≤
              D / √(k : ℝ) +
                gaussianQ
                  ((blecMean m n p - (k : ℝ) * gaussianRateDistortion σ d -
                      (1 / 2 : ℝ) * Real.log (k : ℝ)) /
                    combinedStdDev m n k p) := by
  obtain ⟨k₀, hk₀, D, hD, habs⟩ := abs_nonasymptoticAchievabilityBound_sub_normal_le hδ m
  refine ⟨k₀, hk₀, D, hD, fun {σ d} hσ hd hdδ n {p} hp {k} hk ↦ ?_⟩
  linarith [(abs_le.mp (habs hσ hd hdδ n hp hk)).2]

/-- Single-normal-tail semi-asymptotic achievability bound: for fixed `σ > 0`, `d ∈ (0, σ^2)`, and
`m : ℕ`, there exist `k₀ ≥ 1` and `D > 0` (depending only on `d / σ^2` and `m`) upper-bounding
`nonasymptoticAchievabilityBound` by `D / √k` plus the single normal tail `gaussianQ` at
`(blecMean m n p - k * R(d) - (1/2) * log k) / combinedStdDev m n k p`. -/
theorem semi_asymptotic_normal_bound {σ d : ℝ} (hσ : 0 < σ) (hd : d ∈ Ioo (0 : ℝ) (σ ^ 2))
    (m : ℕ) :
    ∃ k₀ ≥ 1, ∃ D > 0,
      ∀ (n : ℕ) {p : Fin n → ℝ}, (∀ i, p i ∈ Icc (0 : ℝ) 1) →
        ∀ {k : ℕ}, k₀ ≤ k →
          nonasymptoticAchievabilityBound m n k p σ d ≤
            D / √(k : ℝ) +
              gaussianQ
                ((blecMean m n p - (k : ℝ) * gaussianRateDistortion σ d -
                    (1 / 2 : ℝ) * Real.log (k : ℝ)) /
                  combinedStdDev m n k p) := by
  have hδ : d / σ ^ 2 ∈ Ioo (0 : ℝ) 1 :=
    ⟨div_pos hd.1 (sq_pos_of_pos hσ), (div_lt_one (sq_pos_of_pos hσ)).mpr hd.2⟩
  obtain ⟨k₀, hk₀, D, hD, hbound⟩ := semi_asymptotic_normal_bound_of_delta hδ m
  exact ⟨k₀, hk₀, D, hD, fun n {p} hp {k} hk ↦ hbound hσ hd rfl n hp hk⟩

/-- Operational single-normal-tail semi-asymptotic achievability: for fixed `σ > 0`,
`d ∈ (0, σ^2)`, and `m : ℕ`, there exist `k₀ ≥ 1` and `D > 0` (depending only on `d / σ^2` and `m`)
such that whenever `ε` exceeds the single normal tail `gaussianQ` plus `D / √k`, both deterministic
and randomized $(d, \epsilon, n, k)$ source–channel codes exist. -/
theorem exists_jscc_code_of_normal_bound.{u} {σ d : ℝ} (hσ : 0 < σ) (hd : d ∈ Ioo (0 : ℝ) (σ ^ 2))
    (m : ℕ) :
    ∃ k₀ ≥ 1, ∃ D > 0,
      ∀ (n : ℕ) {p : Fin n → ℝ}, (∀ i, p i ∈ Icc (0 : ℝ) 1) →
        ∀ {k : ℕ}, k₀ ≤ k → ∀ {ε : ℝ},
          D / √(k : ℝ) +
              gaussianQ
                ((blecMean m n p - (k : ℝ) * gaussianRateDistortion σ d -
                    (1 / 2 : ℝ) * Real.log (k : ℝ)) /
                  combinedStdDev m n k p) ≤ ε →
            ExistsDeterministicJSCCCode m n k p σ d ε ∧
              ExistsJSCCCode.{u} m n k p σ d ε := by
  obtain ⟨k₀, hk₀, D, hD, hbound⟩ := semi_asymptotic_normal_bound hσ hd m
  refine ⟨k₀, hk₀, D, hD, fun n {p} hp {k} hk {ε} hε ↦ ?_⟩
  have hdet := exists_jscc_code_of_nonasymptoticAchievabilityBound
    (hk₀.trans hk) hσ hd hp ((hbound n hp hk).trans hε)
  exact ⟨hdet, hdet.existsJSCCCode.{u}⟩

/-! ### 4. Channel-uniform semi-asymptotic achievability (Theorem 2) -/

private lemma gaussianQ_sub_ge_of_Icc {q x : ℝ} (hqx : q ≤ x) (hx1 : x ≤ q + 1) :
    let φMin : ℝ := (√(2 * Real.pi))⁻¹ * Real.exp (-max (q ^ 2) ((q + 1) ^ 2) / 2)
    φMin * (x - q) ≤ gaussianQ q - gaussianQ x := by
  intro φMin
  let g : ℝ → ℝ := fun t ↦ cdf (gaussianReal 0 1) t - φMin * t
  have hg_deriv : ∀ t : ℝ, HasDerivAt g (gaussianPDFReal 0 1 t - φMin) t := fun t ↦ by
    have hcdf : HasDerivAt (cdf (gaussianReal 0 1)) (gaussianPDFReal 0 1 t) t :=
      TauCeti.Probability.hasDerivAt_cdf_gaussianReal 0 one_ne_zero t
    have hlin : HasDerivAt (fun s : ℝ ↦ φMin * s) φMin t := by
      simpa using (hasDerivAt_id t).const_mul φMin
    exact hcdf.sub hlin
  have hg_cont : ContinuousOn g (Icc q x) :=
    fun t _ ↦ (hg_deriv t).continuousAt.continuousWithinAt
  have hg_diff : DifferentiableOn ℝ g (interior (Icc q x)) :=
    fun t _ ↦ (hg_deriv t).differentiableAt.differentiableWithinAt
  have hg_nonneg : ∀ t ∈ interior (Icc q x), 0 ≤ deriv g t := by
    intro t ht
    have ht_Icc : t ∈ Icc q x := interior_subset ht
    rw [(hg_deriv t).deriv, sub_nonneg, ProbabilityTheory.gaussianPDFReal_def]
    simp only [NNReal.coe_one, mul_one, sub_zero]
    have htsq : t ^ 2 ≤ max (q ^ 2) ((q + 1) ^ 2) := by
      have ht_le : t ≤ q + 1 := ht_Icc.2.trans hx1
      rcases le_or_gt 0 t with ht0 | ht0
      · exact (pow_le_pow_left₀ ht0 ht_le 2).trans (le_max_right _ _)
      · have habs : |t| ≤ |q| := by
          rw [abs_of_neg ht0, abs_of_neg (lt_of_le_of_lt ht_Icc.1 ht0)]
          linarith [ht_Icc.1]
        exact (by simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg t) habs 2 :
          t ^ 2 ≤ q ^ 2).trans (le_max_left _ _)
    exact mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (by linarith)) (by positivity)
  have hmono := monotoneOn_of_deriv_nonneg (convex_Icc q x) hg_cont hg_diff hg_nonneg
  have hle := hmono (left_mem_Icc.mpr hqx) (right_mem_Icc.mpr hqx) hqx
  dsimp only [g] at hle
  rw [ProbabilityTheory.gaussianQ_eq_one_sub_cdf, ProbabilityTheory.gaussianQ_eq_one_sub_cdf]
  linarith

/-- Channel-uniform `(δ, ε, m)`-parametrized semi-asymptotic achievability: for every
`δ ∈ (0, 1)`, `ε ∈ (0, 1)`, and `m : ℕ`, there exist `k₀ ≥ 1` and `C > 0` depending only on
`(δ, ε, m)` such that for all `(σ, d)` with `d / σ^2 = δ`, all `n : ℕ`, `p : Fin n → [0, 1]`, and
`k ≥ k₀`, the third-order information-balance inequality with `stdNormalUpperQuantile ε` implies
`nonasymptoticAchievabilityBound m n k p σ d ≤ ε` and existence of both deterministic and
randomized $(d, \epsilon, n, k)$ source–channel codes. -/
theorem channel_uniform_achievability_of_delta.{u}
    {δ : ℝ} (hδ : δ ∈ Ioo (0 : ℝ) 1) {ε : ℝ} (hε : ε ∈ Ioo (0 : ℝ) 1) (m : ℕ) :
    ∃ k₀ ≥ 1, ∃ C > 0,
      ∀ {σ d : ℝ}, 0 < σ → d ∈ Ioo (0 : ℝ) (σ ^ 2) → d / σ ^ 2 = δ →
        ∀ (n : ℕ) {p : Fin n → ℝ}, (∀ i, p i ∈ Icc (0 : ℝ) 1) →
          ∀ {k : ℕ}, k₀ ≤ k →
            √((k : ℝ) / 2 + (Real.log ((2 : ℝ) ^ m)) ^ 2 * ∑ i : Fin n, p i * (1 - p i)) *
                stdNormalUpperQuantile ε + (1 / 2 : ℝ) * Real.log (k : ℝ) + C ≤
              Real.log ((2 : ℝ) ^ m) * ∑ i : Fin n, (1 - p i) -
                ((k : ℝ) / 2) * Real.log (σ ^ 2 / d) →
            nonasymptoticAchievabilityBound m n k p σ d ≤ ε ∧
              ExistsDeterministicJSCCCode m n k p σ d ε ∧
              ExistsJSCCCode.{u} m n k p σ d ε := by
  obtain ⟨k₁, hk₁, D, hD, hprop4⟩ := semi_asymptotic_normal_bound_of_delta hδ m
  let q : ℝ := stdNormalUpperQuantile ε
  have hQq : gaussianQ q = ε := ProbabilityTheory.gaussianQ_stdNormalUpperQuantile hε
  have hQ_gap : 0 < ε - gaussianQ (q + 1) := by
    rw [← hQq]
    exact sub_pos.mpr (ProbabilityTheory.strictAnti_gaussianQ (by linarith))
  let Rδ : ℝ := (1 / 2 : ℝ) * (-Real.log δ)
  have hRδ_pos : 0 < Rδ := by
    dsimp [Rδ]
    exact mul_pos (by norm_num) (neg_pos.mpr (Real.log_neg hδ.1 hδ.2))
  let h : ℝ := Real.log ((2 : ℝ) ^ m)
  have hh_nonneg : 0 ≤ h := Real.log_nonneg (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2))
  let A : ℝ := 1 / 2 + h * (Rδ + 1 / 2)
  have hA_pos : 0 < A := by dsimp [A]; positivity
  let B : ℝ := h * |q + 1|
  have hB_nonneg : 0 ≤ B := by positivity
  let CS : ℝ := 2 * B + √(2 * A)
  have hCS_pos : 0 < CS := by
    have : 0 < √(2 * A) := Real.sqrt_pos.mpr (by positivity)
    dsimp [CS]; positivity
  let φMin : ℝ := (√(2 * Real.pi))⁻¹ * Real.exp (-max (q ^ 2) ((q + 1) ^ 2) / 2)
  have hφMin_pos : 0 < φMin := by dsimp [φMin]; positivity
  let C : ℝ := CS * D / φMin
  have hC_pos : 0 < C := by dsimp [C]; positivity
  let k_large : ℕ := Nat.ceil ((D / (ε - gaussianQ (q + 1))) ^ 2)
  let k₀ : ℕ := max k₁ k_large
  refine ⟨k₀, hk₁.trans (le_max_left _ _), C, hC_pos, ?_⟩
  intro σ d hσ hd hdδ n p hp k hk hcond
  have hk1 : 1 ≤ k := hk₁.trans ((le_max_left k₁ k_large).trans hk)
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk1
  have hsqk_pos : 0 < √(k : ℝ) := Real.sqrt_pos.mpr hk_pos
  have hSnk_pos : 0 < combinedStdDev m n k p := combinedStdDev_pos m n hk1 hp
  have hRd_eq : ((k : ℝ) / 2) * Real.log (σ ^ 2 / d) = (k : ℝ) * gaussianRateDistortion σ d := by
    rw [gaussianRateDistortion_of_lt hd.1 hd.2]; ring
  have hRδ_eq : gaussianRateDistortion σ d = Rδ := by
    rw [gaussianRateDistortion_of_lt hd.1 hd.2, show σ ^ 2 / d = δ⁻¹ by rw [← hdδ, inv_div],
      Real.log_inv]
  have hcond_std :
      combinedStdDev m n k p * q + (1 / 2 : ℝ) * Real.log (k : ℝ) + C ≤
        blecMean m n p - (k : ℝ) * gaussianRateDistortion σ d := by
    rw [← hRd_eq, blecMean_def, combinedStdDev_def, blecVariance_def]
    exact hcond
  let x : ℝ :=
    (blecMean m n p - (k : ℝ) * gaussianRateDistortion σ d - (1 / 2 : ℝ) * Real.log (k : ℝ)) /
      combinedStdDev m n k p
  have hx_ge : q + C / combinedStdDev m n k p ≤ x := by
    have hrew : q + C / combinedStdDev m n k p =
        (combinedStdDev m n k p * q + C) / combinedStdDev m n k p := by
      rw [add_div, mul_div_cancel_left₀ q hSnk_pos.ne']
    rw [hrew]
    dsimp [x]
    rw [div_le_div_iff_of_pos_right hSnk_pos]
    linarith
  have hbound_le_ε : nonasymptoticAchievabilityBound m n k p σ d ≤ ε := by
    refine (hprop4 hσ hd hdδ n hp ((le_max_left k₁ k_large).trans hk)).trans ?_
    change D / √(k : ℝ) + gaussianQ x ≤ ε
    rcases le_or_gt (q + 1) x with hlarge | hsmall
    · have hQx : gaussianQ x ≤ gaussianQ (q + 1) :=
        ProbabilityTheory.strictAnti_gaussianQ.antitone hlarge
      have hk_ge_large : ((D / (ε - gaussianQ (q + 1))) ^ 2 : ℝ) ≤ (k : ℝ) :=
        (Nat.le_ceil _).trans (by exact_mod_cast ((le_max_right k₁ k_large).trans hk))
      have hD_div : D / √(k : ℝ) ≤ ε - gaussianQ (q + 1) := by
        have hsqrt_le : D / (ε - gaussianQ (q + 1)) ≤ √(k : ℝ) := by
          rw [← Real.sqrt_sq (by positivity : 0 ≤ D / (ε - gaussianQ (q + 1)))]
          exact Real.sqrt_le_sqrt hk_ge_large
        rw [div_le_iff₀ hsqk_pos]
        calc D = (ε - gaussianQ (q + 1)) * (D / (ε - gaussianQ (q + 1))) := by
              field_simp [hQ_gap.ne']
          _ ≤ (ε - gaussianQ (q + 1)) * √(k : ℝ) :=
              mul_le_mul_of_nonneg_left hsqrt_le hQ_gap.le
      linarith
    · have hqx : q ≤ x := by
        have : 0 < C / combinedStdDev m n k p := div_pos hC_pos hSnk_pos
        linarith
      have hlogk_le : Real.log (k : ℝ) ≤ (k : ℝ) :=
        (Real.log_le_sub_one_of_pos hk_pos).trans (by linarith)
      have hmean_upper :
           blecMean m n p ≤ (Rδ + 1 / 2) * (k : ℝ) + |q + 1| * combinedStdDev m n k p := by
        have hnum :
            blecMean m n p - (k : ℝ) * gaussianRateDistortion σ d -
                (1 / 2 : ℝ) * Real.log (k : ℝ) ≤
              (q + 1) * combinedStdDev m n k p :=
          ((div_lt_iff₀ hSnk_pos).mp hsmall).le
        have hq_abs : (q + 1) * combinedStdDev m n k p ≤ |q + 1| * combinedStdDev m n k p :=
          mul_le_mul_of_nonneg_right (le_abs_self _) hSnk_pos.le
        rw [hRδ_eq] at hnum
        linarith
      have hvar_upper :
          (combinedStdDev m n k p) ^ 2 ≤ A * (k : ℝ) + B * combinedStdDev m n k p := by
        have hv_nn := blecVariance_nonneg m n hp
        have hSnk_sq : (combinedStdDev m n k p) ^ 2 = (k : ℝ) / 2 + blecVariance m n p := by
          rw [combinedStdDev_def, Real.sq_sqrt (by positivity)]
        have hv_le := (blecVariance_le_log_mul_blecMean m n hp).trans
          (mul_le_mul_of_nonneg_left hmean_upper hh_nonneg)
        rw [hSnk_sq]
        dsimp [A, B, h] at hv_le ⊢
        linarith
      have hSnk_upper : combinedStdDev m n k p ≤ CS * √(k : ℝ) := by
        have h1_le_sqk : 1 ≤ √(k : ℝ) := by
          rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (Nat.one_le_cast.mpr hk1)
        rcases le_or_gt (combinedStdDev m n k p) (2 * B) with hS1 | hS2
        · calc combinedStdDev m n k p
              ≤ 2 * B * 1 := by linarith
            _ ≤ 2 * B * √(k : ℝ) := mul_le_mul_of_nonneg_left h1_le_sqk (by positivity)
            _ ≤ CS * √(k : ℝ) :=
                mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) hsqk_pos.le
        · have hsq_lt : (combinedStdDev m n k p) ^ 2 ≤ 2 * A * (k : ℝ) := by
            have hBS : B * combinedStdDev m n k p < (combinedStdDev m n k p) ^ 2 / 2 := by
              nlinarith
            linarith
          have hS_le_sqrt : combinedStdDev m n k p ≤ √(2 * A) * √(k : ℝ) := by
            rw [← Real.sqrt_mul (by positivity : 0 ≤ 2 * A), ← Real.sqrt_sq hSnk_pos.le]
            exact Real.sqrt_le_sqrt hsq_lt
          exact hS_le_sqrt.trans
            (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) hsqk_pos.le)
      have hgap : D / (φMin * √(k : ℝ)) ≤ x - q := by
        have hC_div : C / (CS * √(k : ℝ)) ≤ C / combinedStdDev m n k p :=
          div_le_div_of_nonneg_left hC_pos.le hSnk_pos hSnk_upper
        have hC_eq : C / (CS * √(k : ℝ)) = D / (φMin * √(k : ℝ)) := by
          dsimp [C]; field_simp [hCS_pos.ne', hφMin_pos.ne', hsqk_pos.ne']
        linarith
      have hmvt := gaussianQ_sub_ge_of_Icc hqx hsmall.le
      have hmul_gap : D / √(k : ℝ) ≤ φMin * (x - q) := by
        calc D / √(k : ℝ)
            = φMin * (D / (φMin * √(k : ℝ))) := by field_simp [hφMin_pos.ne', hsqk_pos.ne']
          _ ≤ φMin * (x - q) := mul_le_mul_of_nonneg_left hgap hφMin_pos.le
      linarith [hQq]
  have hdet := exists_jscc_code_of_nonasymptoticAchievabilityBound hk1 hσ hd hp hbound_le_ε
  exact ⟨hbound_le_ε, hdet, hdet.existsJSCCCode.{u}⟩

/-- Channel-uniform semi-asymptotic achievability: for fixed `σ > 0`, `d ∈ (0, σ^2)`, `ε ∈ (0, 1)`,
and `m : ℕ`, there exist `k₀ ≥ 1` and `C > 0` (depending only on `d / σ^2`, `ε`, and `m`) such that
for every `n : ℕ`, erasure profile `p : Fin n → [0, 1]`, and `k ≥ k₀` satisfying the third-order
information-balance inequality with `stdNormalUpperQuantile ε`,
`nonasymptoticAchievabilityBound m n k p σ d ≤ ε`, and both deterministic and randomized
$(d, \epsilon, n, k)$ source–channel codes exist. -/
theorem semi_asymptotic_achievability.{u} {σ d ε : ℝ} (hσ : 0 < σ)
    (hd : d ∈ Ioo (0 : ℝ) (σ ^ 2)) (hε : ε ∈ Ioo (0 : ℝ) 1) (m : ℕ) :
    ∃ k₀ ≥ 1, ∃ C > 0,
      ∀ (n : ℕ) {p : Fin n → ℝ}, (∀ i, p i ∈ Icc (0 : ℝ) 1) →
        ∀ {k : ℕ}, k₀ ≤ k →
          √((k : ℝ) / 2 + (Real.log ((2 : ℝ) ^ m)) ^ 2 * ∑ i : Fin n, p i * (1 - p i)) *
              stdNormalUpperQuantile ε + (1 / 2 : ℝ) * Real.log (k : ℝ) + C ≤
            Real.log ((2 : ℝ) ^ m) * ∑ i : Fin n, (1 - p i) -
              ((k : ℝ) / 2) * Real.log (σ ^ 2 / d) →
          nonasymptoticAchievabilityBound m n k p σ d ≤ ε ∧
            ExistsDeterministicJSCCCode m n k p σ d ε ∧
            ExistsJSCCCode.{u} m n k p σ d ε := by
  have hδ : d / σ ^ 2 ∈ Ioo (0 : ℝ) 1 :=
    ⟨div_pos hd.1 (sq_pos_of_pos hσ), (div_lt_one (sq_pos_of_pos hσ)).mpr hd.2⟩
  obtain ⟨k₀, hk₀, C, hC, hthm⟩ := channel_uniform_achievability_of_delta.{u} hδ hε m
  exact ⟨k₀, hk₀, C, hC, fun n {p} hp {k} hk hcond ↦ hthm hσ hd rfl n hp hk hcond⟩

end Papers.arxiv_2609_38725
