module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yifei Xiong, Nianqiao Phyllis Ju, Vinayak
   Rao, "Statistical Properties of Nonparametric MLE under Laplace Noise", arXiv:2608.25997,
   https://arxiv.org/abs/2608.25997. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_25997.FourierDeconvSplit

import Mathlib.Analysis.Fourier.FourierTransformDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import TauCeti.Analysis.Fourier.LpSpace
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Deconvolution Kernel L¹ Bounds (Lemmas 4.3, 4.4, 4.5)

Formalizes the three $L^1$ estimates of Section 4 and Appendix B of `arXiv:2608.25997`:
1. `prob_cdf_shift`, `wassersteinIcc_cdf_shift`, `integrable_probBiasFunc`, `integrable_biasFunc`,
   `probBiasFunc_l1_le`, `biasFunc_l1_le` (Lemma 4.3)
2. `k1_l1_le` (Lemma 4.4)
3. `K2_l1_le` (Lemma 4.5)
-/

public section

noncomputable section

open Filter MeasureTheory Set TopologicalSpace
open scoped ContDiff ENNReal FourierTransform NNReal Real Topology

namespace Papers.arxiv_2608_25997

private lemma continuous_deriv {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℝ → F} (hf : ContDiff ℝ 1 f) : Continuous (deriv f) :=
  (show deriv f = fun x ↦ fderiv ℝ f x 1 from funext fun _ ↦ fderiv_apply_one_eq_deriv.symm) ▸
    (hf.continuous_fderiv one_ne_zero).clm_apply continuous_const

private lemma lt_abs_of_notMem_Icc {R u : ℝ} (hu : u ∉ Set.Icc (-R) R) : R < |u| := by
  rw [Set.mem_Icc, not_and_or, not_le, not_le] at hu
  exact hu.elim (fun h ↦ lt_of_lt_of_le (by linarith) (neg_le_abs u))
    fun h ↦ lt_of_lt_of_le h (le_abs_self u)

private lemma integral_sub_right_real {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ → E) (c : ℝ) : ∫ x : ℝ, f (x - c) = ∫ x : ℝ, f x :=
  (measurePreserving_sub_right volume c).integral_comp
    (Homeomorph.subRight c).measurableEmbedding f

section FrequencyBounds

private lemma cdf_shift_nonneg (g : Measure ℝ) [IsProbabilityMeasure g]
    {s : ℝ} (hs : 0 ≤ s) :
    Integrable (fun x : ℝ ↦ ProbabilityTheory.cdf g x - ProbabilityTheory.cdf g (x - s)) ∧
      ∫ x : ℝ, (ProbabilityTheory.cdf g x - ProbabilityTheory.cdf g (x - s)) = s := by
  have hnn : ∀ x : ℝ, 0 ≤ ProbabilityTheory.cdf g x - ProbabilityTheory.cdf g (x - s) :=
    fun x ↦ sub_nonneg.mpr (ProbabilityTheory.monotone_cdf g (sub_le_self x hs))
  have hof : ∀ x : ℝ, ENNReal.ofReal
      (ProbabilityTheory.cdf g x - ProbabilityTheory.cdf g (x - s)) =
      g (Set.Ioc (x - s) x) := fun x ↦ by
    have hsub : Set.Iic (x - s) ⊆ Set.Iic x := Set.Iic_subset_Iic.mpr (sub_le_self x hs)
    rw [← ENNReal.ofReal_toReal (measure_ne_top g (Set.Ioc (x - s) x))]
    congr 1; rw [ProbabilityTheory.cdf_eq_real, ProbabilityTheory.cdf_eq_real, measureReal_def,
      measureReal_def, show Set.Ioc (x - s) x = Set.Iic x \ Set.Iic (x - s) by
        ext y; simp [and_comm],
      measure_sdiff hsub measurableSet_Iic.nullMeasurableSet (measure_ne_top _ _),
      ENNReal.toReal_sub_of_le (measure_mono hsub) (measure_ne_top _ _)]
  let S : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.1 - s < p.2 ∧ p.2 ≤ p.1}
  have hS_meas : MeasurableSet S :=
    (measurableSet_lt (measurable_fst.sub measurable_const) measurable_snd).inter
      (measurableSet_le measurable_snd measurable_fst)
  have hlint : ∫⁻ x : ℝ, ENNReal.ofReal
      (ProbabilityTheory.cdf g x - ProbabilityTheory.cdf g (x - s)) = ENNReal.ofReal s := by
    calc ∫⁻ x : ℝ, ENNReal.ofReal
          (ProbabilityTheory.cdf g x - ProbabilityTheory.cdf g (x - s))
        = ∫⁻ x : ℝ, ∫⁻ θ : ℝ, S.indicator (fun _ ↦ (1 : ℝ≥0∞)) (x, θ) ∂g :=
          lintegral_congr fun x ↦ by
            rw [hof x, ← lintegral_indicator_one measurableSet_Ioc]
            exact lintegral_congr fun _ ↦ by simp [S, Set.indicator_apply]
      _ = ∫⁻ θ : ℝ, (∫⁻ x : ℝ, S.indicator (fun _ ↦ (1 : ℝ≥0∞)) (x, θ)) ∂g :=
          lintegral_lintegral_swap (f := fun x θ ↦ S.indicator (fun _ ↦ (1 : ℝ≥0∞)) (x, θ))
            (measurable_const.indicator hS_meas).aemeasurable
      _ = ∫⁻ _ : ℝ, ENNReal.ofReal s ∂g := lintegral_congr fun θ ↦ by
          rw [show (fun x : ℝ ↦ S.indicator (fun _ ↦ (1 : ℝ≥0∞)) (x, θ)) =
              (Set.Ico θ (θ + s)).indicator 1 from by
            ext x; simp [S, Set.indicator_apply, sub_lt_iff_lt_add, and_comm],
            lintegral_indicator_one measurableSet_Ico, Real.volume_Ico, add_sub_cancel_left]
      _ = ENNReal.ofReal s := by simp
  have hint : Integrable (fun x : ℝ ↦
      ProbabilityTheory.cdf g x - ProbabilityTheory.cdf g (x - s)) :=
    ⟨((ProbabilityTheory.monotone_cdf g).measurable.sub
      ((ProbabilityTheory.monotone_cdf g).measurable.comp
        (measurable_id.sub_const s))).aestronglyMeasurable,
      by rw [hasFiniteIntegral_iff_eNorm]; simp_rw [Real.eNorm_eq_ofReal_abs,
        abs_of_nonneg (hnn _), hlint]; exact ENNReal.ofReal_lt_top⟩
  refine ⟨hint, (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg hnn) hs).mp ?_⟩
  rw [ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ hnn), hlint]

private lemma integrable_cdf_sub_shift (g : Measure ℝ) [IsProbabilityMeasure g] (t : ℝ) :
    Integrable (fun x : ℝ ↦ ProbabilityTheory.cdf g (x - t) - ProbabilityTheory.cdf g x) := by
  by_cases ht : 0 ≤ t
  · exact (cdf_shift_nonneg g ht).1.neg.congr (ae_of_all _ fun _ ↦ by simp)
  · exact ((cdf_shift_nonneg g (s := -t) (by linarith)).1.comp_sub_right t).congr
      (ae_of_all _ fun _ ↦ by dsimp only; rw [sub_neg_eq_add, sub_add_cancel])

/-- 1D CDF shift identity (Eq. (27)) for an arbitrary probability measure on `ℝ`:
`∫ x, |G(x - t) - G(x)| = |t|`. -/
theorem prob_cdf_shift (g : Measure ℝ) [IsProbabilityMeasure g] (t : ℝ) :
    ∫ x : ℝ, |ProbabilityTheory.cdf g (x - t) - ProbabilityTheory.cdf g x| = |t| := by
  by_cases ht : 0 ≤ t
  · rw [abs_of_nonneg ht,
      show (fun x : ℝ ↦ |ProbabilityTheory.cdf g (x - t) - ProbabilityTheory.cdf g x|) =
        fun x ↦ ProbabilityTheory.cdf g x - ProbabilityTheory.cdf g (x - t) from funext fun x ↦ by
      rw [abs_sub_comm,
        abs_of_nonneg (sub_nonneg.mpr (ProbabilityTheory.monotone_cdf g (sub_le_self x ht)))]]
    exact (cdf_shift_nonneg g ht).2
  · rw [abs_of_neg (not_le.mp ht),
      show (fun x : ℝ ↦ |ProbabilityTheory.cdf g (x - t) - ProbabilityTheory.cdf g x|) =
        fun x ↦ ProbabilityTheory.cdf g (x - t) - ProbabilityTheory.cdf g ((x - t) - (-t)) from
        funext fun x ↦ by
      rw [sub_neg_eq_add, sub_add_cancel,
        abs_of_nonneg (sub_nonneg.mpr (ProbabilityTheory.monotone_cdf g (by linarith)))],
      integral_sub_right_real
        (fun u : ℝ ↦ ProbabilityTheory.cdf g u - ProbabilityTheory.cdf g (u - (-t))) t]
    exact (cdf_shift_nonneg g (s := -t) (by linarith)).2

/-- 1D CDF shift identity (Eq. (27)) on `WassersteinIcc 1 (-a) a`. -/
theorem wassersteinIcc_cdf_shift {a : ℝ} (g : MeasureTheory.WassersteinIcc 1 (-a) a) (t : ℝ) :
    ∫ x : ℝ, |g.cdf (x - t) - g.cdf x| = |t| := by
  simpa only [MeasureTheory.WassersteinIcc.cdf_apply] using prob_cdf_shift g.toMeasure t

private lemma probBiasFunc_prod_integrable (d : AdmissibleDeconvKernel) {h : ℝ} (hh : 0 < h)
    (g : Measure ℝ) [IsProbabilityMeasure g] :
    (∀ x : ℝ, probBiasFunc d h g x =
        ∫ u : ℝ, (ProbabilityTheory.cdf g x - ProbabilityTheory.cdf g (x - h * u)) * d.k u) ∧
      Integrable (fun p : ℝ × ℝ ↦
        (ProbabilityTheory.cdf g p.1 - ProbabilityTheory.cdf g (p.1 - h * p.2)) * d.k p.2)
        (volume.prod volume) ∧
      (∀ u : ℝ, ∫ x : ℝ, ‖(ProbabilityTheory.cdf g x - ProbabilityTheory.cdf g (x - h * u)) *
        d.k u‖ = h * (|u| * |d.k u|)) := by
  have hcdf_bd : ∀ z : ℝ, ‖(ProbabilityTheory.cdf g z : ℝ)‖ ≤ 1 := fun z ↦ by
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨by linarith [ProbabilityTheory.cdf_nonneg g z], ProbabilityTheory.cdf_le_one g z⟩
  have hbias : ∀ x : ℝ, probBiasFunc d h g x =
      ∫ u : ℝ, (ProbabilityTheory.cdf g x - ProbabilityTheory.cdf g (x - h * u)) * d.k u :=
    fun x ↦ by
      have hi1 : Integrable (fun u : ℝ ↦ ProbabilityTheory.cdf g x * d.k u) :=
        d.k_integrable.const_mul _
      have hi2 : Integrable (fun u : ℝ ↦ ProbabilityTheory.cdf g (x - h * u) * d.k u) :=
        d.k_integrable.bdd_mul ((ProbabilityTheory.monotone_cdf g).measurable.comp
          (measurable_const.sub (measurable_const.mul measurable_id))).aestronglyMeasurable
          (ae_of_all _ fun u ↦ hcdf_bd _)
      have hconv : ∫ y : ℝ, ProbabilityTheory.cdf g (x - y) * scaledKernel d h y =
          ∫ u : ℝ, ProbabilityTheory.cdf g (x - h * u) * d.k u := by
        have hsub := Measure.integral_comp_mul_left
          (fun y : ℝ ↦ ProbabilityTheory.cdf g (x - y) * scaledKernel d h y) h
        have hin : (fun u : ℝ ↦ ProbabilityTheory.cdf g (x - h * u) * scaledKernel d h (h * u)) =
            fun u ↦ h⁻¹ * (ProbabilityTheory.cdf g (x - h * u) * d.k u) := funext fun u ↦ by
          rw [scaledKernel_def, mul_div_cancel_left₀ u hh.ne']; ring
        rw [hin, integral_const_mul, abs_inv, abs_of_pos hh, smul_eq_mul] at hsub
        exact (mul_left_cancel₀ (inv_ne_zero hh.ne') hsub).symm
      have hsub := integral_sub hi1 hi2
      rw [integral_const_mul, d.k_integral_one, mul_one] at hsub
      rw [probBiasFunc_def, hconv, ← hsub]
      exact integral_congr_ae (ae_of_all _ fun _ ↦ (sub_mul _ _ _).symm)
  have hint_x : ∀ u : ℝ,
      ∫ x : ℝ, ‖(ProbabilityTheory.cdf g x - ProbabilityTheory.cdf g (x - h * u)) * d.k u‖ =
        h * (|u| * |d.k u|) := fun u ↦ by
    have heq : (fun x : ℝ ↦
        ‖(ProbabilityTheory.cdf g x - ProbabilityTheory.cdf g (x - h * u)) * d.k u‖) =
        fun x ↦ |ProbabilityTheory.cdf g (x - h * u) - ProbabilityTheory.cdf g x| * |d.k u| :=
      funext fun x ↦ by rw [Real.norm_eq_abs, abs_mul, abs_sub_comm]
    rw [heq, integral_mul_const, prob_cdf_shift g (h * u), abs_mul, abs_of_pos hh]; ring
  refine ⟨hbias, ?_, hint_x⟩
  have hmeas : AEStronglyMeasurable
      (fun p : ℝ × ℝ ↦
        (ProbabilityTheory.cdf g p.1 - ProbabilityTheory.cdf g (p.1 - h * p.2)) * d.k p.2)
      (volume.prod volume) :=
    (((ProbabilityTheory.monotone_cdf g).measurable.comp measurable_fst).sub
      ((ProbabilityTheory.monotone_cdf g).measurable.comp
        (measurable_fst.sub (measurable_const.mul measurable_snd)))).aestronglyMeasurable.mul
      (d.k_integrable.aestronglyMeasurable.comp_quasiMeasurePreserving
        Measure.quasiMeasurePreserving_snd)
  rw [integrable_prod_iff' hmeas]
  refine ⟨ae_of_all _ fun u ↦
      ((integrable_cdf_sub_shift g (h * u)).neg.mul_const (d.k u)).congr
        (ae_of_all _ fun x ↦ by simp only [Pi.neg_apply]; ring), ?_⟩
  simp_rw [hint_x]; exact d.k_first_moment.const_mul h

/-- Integrability of the kernel smoothing bias `probBiasFunc d h g` for `h > 0`. -/
theorem integrable_probBiasFunc (d : AdmissibleDeconvKernel) {h : ℝ} (hh : 0 < h)
    (g : Measure ℝ) [IsProbabilityMeasure g] : Integrable (probBiasFunc d h g) :=
  (probBiasFunc_prod_integrable d hh g).2.1.integral_prod_left.congr
    (ae_of_all _ fun x ↦ ((probBiasFunc_prod_integrable d hh g).1 x).symm)

/-- Integrability of the kernel smoothing bias `biasFunc d h g` for `h > 0`. -/
theorem integrable_biasFunc (d : AdmissibleDeconvKernel) {a h : ℝ} (hh : 0 < h)
    (g : MeasureTheory.WassersteinIcc 1 (-a) a) : Integrable (biasFunc d h g) :=
  (integrable_probBiasFunc d hh g.toMeasure).congr
    (ae_of_all _ fun x ↦ (biasFunc_eq_probBiasFunc d h g x).symm)

/-- Smoothing bias $L^1$ bound (Lemma 4.3, Eq. (9)) for an
arbitrary probability measure `g` on `ℝ`:
`∫ x, |probBiasFunc d h g x| ≤ (∫ x, |x| * |d.k x|) * h` for `h > 0`. -/
theorem probBiasFunc_l1_le (d : AdmissibleDeconvKernel) {h : ℝ} (hh : 0 < h)
    (g : Measure ℝ) [IsProbabilityMeasure g] :
    ∫ x : ℝ, |probBiasFunc d h g x| ≤ (∫ x : ℝ, |x| * |d.k x|) * h := by
  obtain ⟨hbias, hprod, hint_x⟩ := probBiasFunc_prod_integrable d hh g
  calc ∫ x : ℝ, |probBiasFunc d h g x|
      = ∫ x : ℝ, ‖∫ u : ℝ,
          (ProbabilityTheory.cdf g x - ProbabilityTheory.cdf g (x - h * u)) * d.k u‖ :=
        integral_congr_ae (ae_of_all _ fun x ↦ by dsimp only; rw [hbias x, Real.norm_eq_abs])
    _ ≤ ∫ x : ℝ, ∫ u : ℝ,
          ‖(ProbabilityTheory.cdf g x - ProbabilityTheory.cdf g (x - h * u)) * d.k u‖ :=
        integral_mono ((integrable_probBiasFunc d hh g).norm.congr (ae_of_all _ fun x ↦ by
          dsimp only; rw [hbias x, Real.norm_eq_abs]))
          hprod.norm.integral_prod_left fun x ↦ norm_integral_le_integral_norm _
    _ = ∫ u : ℝ, ∫ x : ℝ,
          ‖(ProbabilityTheory.cdf g x - ProbabilityTheory.cdf g (x - h * u)) * d.k u‖ :=
        integral_integral_swap hprod.norm
    _ = ∫ u : ℝ, h * (|u| * |d.k u|) := integral_congr_ae (ae_of_all _ fun u ↦ hint_x u)
    _ = (∫ x : ℝ, |x| * |d.k x|) * h := by rw [integral_const_mul, mul_comm]

/-- Smoothing bias $L^1$ bound (Lemma 4.3, Eq. (9)) on
`WassersteinIcc 1 (-a) a`: `∫ x, |biasFunc d h g x| ≤ (∫ x, |x| * |d.k x|) * h` for `h > 0`. -/
theorem biasFunc_l1_le (d : AdmissibleDeconvKernel) {a h : ℝ} (hh : 0 < h)
    (g : MeasureTheory.WassersteinIcc 1 (-a) a) :
    ∫ x : ℝ, |biasFunc d h g x| ≤ (∫ x : ℝ, |x| * |d.k x|) * h :=
  (integral_congr_ae (ae_of_all _ fun x ↦ by rw [biasFunc_eq_probBiasFunc])).trans_le
    (probBiasFunc_l1_le d hh g.toMeasure)

private lemma exists_bound_deriv_χ (d : AdmissibleDeconvKernel) :
    ∃ Mχ : ℝ, 0 ≤ Mχ ∧ ∀ u : ℝ, |deriv d.χ u| ≤ Mχ := by
  obtain ⟨u0, _, hu0⟩ := (isCompact_Icc (a := (-2 : ℝ)) (b := 2)).exists_isMaxOn
    ⟨0, by norm_num, by norm_num⟩ (continuous_deriv d.χ_contDiff).abs.continuousOn
  refine ⟨|deriv d.χ u0|, abs_nonneg _, fun u ↦ ?_⟩
  by_cases hu : u ∈ Set.Icc (-2 : ℝ) 2
  · exact hu0 hu
  · rw [deriv_χ_eq_zero_of_two_le_abs d (lt_abs_of_notMem_Icc hu).le, abs_zero]
    exact abs_nonneg _

private lemma deriv_w1Unit (d : AdmissibleDeconvKernel) (η u : ℝ) :
    deriv (w1Unit d η) u =
      (η : ℂ) * deriv (fun s ↦ paperFourier (fun x ↦ (d.k x : ℂ)) s) (η * u) *
        (d.χ u : ℂ) * ((1 + u ^ 2 : ℝ) : ℂ) +
      paperFourier (fun x ↦ (d.k x : ℂ)) (η * u) * ((deriv d.χ u : ℝ) : ℂ) *
        ((1 + u ^ 2 : ℝ) : ℂ) +
      paperFourier (fun x ↦ (d.k x : ℂ)) (η * u) * (d.χ u : ℂ) * ((2 * u : ℝ) : ℂ) := by
  have hχ : HasDerivAt (fun v : ℝ ↦ (d.χ v : ℂ)) ((deriv d.χ u : ℝ) : ℂ) u :=
    Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt u
      ((contDiff_one_iff_deriv.mp d.χ_contDiff).1 u).hasDerivAt
  have hpoly : HasDerivAt (fun v : ℝ ↦ ((1 + v ^ 2 : ℝ) : ℂ)) ((2 * u : ℝ) : ℂ) u :=
    Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt u <|
      ((hasDerivAt_const u (1 : ℝ)).fun_add ((hasDerivAt_id u).pow 2)).congr_deriv (by
        change (0 : ℝ) + (2 : ℕ) * u ^ (2 - 1) * 1 = 2 * u; ring)
  rw [show w1Unit d η = fun v : ℝ ↦
      paperFourier (fun x ↦ (d.k x : ℂ)) (η * v) * (d.χ v : ℂ) * ((1 + v ^ 2 : ℝ) : ℂ) from
    funext (w1Unit_def d η)]
  exact (((hasDerivAt_paperFourier_k_mul d η u).fun_mul hχ).fun_mul hpoly).deriv.trans
    (by push_cast; ring)

private lemma eLpNorm_indicator_Icc (R A : ℝ) (hR : 0 ≤ R) (hA : 0 ≤ A) :
    eLpNorm ((Set.Icc (-R) R).indicator (fun _ ↦ A)) 2 volume ≠ ⊤ ∧
      (eLpNorm ((Set.Icc (-R) R).indicator (fun _ ↦ A)) 2 volume).toReal =
        A * Real.sqrt (2 * R) := by
  have h_eq : eLpNorm ((Set.Icc (-R) R).indicator (fun _ ↦ A)) 2 volume =
      ‖A‖ₑ * volume (Set.Icc (-R) R) ^ (1 / (2 : ℝ≥0∞).toReal) :=
    MeasureTheory.eLpNorm_indicator_const measurableSet_Icc.nullMeasurableSet two_ne_zero
      ENNReal.ofNat_ne_top
  refine ⟨h_eq ▸ ENNReal.mul_ne_top (by rw [Real.eNorm_eq_ofReal_abs]; exact ENNReal.ofReal_ne_top)
    (ENNReal.rpow_ne_top_of_nonneg (by positivity) isCompact_Icc.measure_lt_top.ne), ?_⟩
  rw [h_eq, one_div, Real.eNorm_eq_ofReal_abs, abs_of_nonneg hA, Real.volume_Icc,
    show R - -R = 2 * R by ring, ENNReal.toReal_ofNat, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal hA, ← ENNReal.toReal_rpow, ENNReal.toReal_ofReal (by linarith),
    Real.sqrt_eq_rpow, one_div]

/-- Low-frequency kernel $L^1$ bound (Lemma 4.4, Eq. (10)):
there exists `C₁ ≥ 0` depending only on `d` such that
`∫ x, |k1 d h b x| ≤ C₁` for `0 < h / b < 1 / 2`. -/
theorem k1_l1_le (d : AdmissibleDeconvKernel) :
    ∃ C₁ : ℝ, 0 ≤ C₁ ∧
      ∀ {h b : ℝ}, 0 < b → 0 < h → h / b < 1 / 2 → ∫ x : ℝ, |k1 d h b x| ≤ C₁ := by
  let M0 : ℝ := ∫ x : ℝ, |d.k x|; let M1 : ℝ := ∫ x : ℝ, |x| * |d.k x|
  have hM0 : 0 ≤ M0 := integral_nonneg fun _ ↦ abs_nonneg _
  have hM1 : 0 ≤ M1 := integral_nonneg fun _ ↦ mul_nonneg (abs_nonneg _) (abs_nonneg _)
  obtain ⟨Mχ, hMχ, hdχ⟩ := exists_bound_deriv_χ d
  let A : ℝ := max (5 * M0) ((1 / 2) * 5 * M1 + 5 * M0 * Mχ + 4 * M0)
  have hA : 0 ≤ A := le_trans (by positivity) (le_max_left _ _)
  let B : ℝ → ℝ := (Set.Icc (-2 : ℝ) 2).indicator (fun _ ↦ A)
  refine ⟨(Real.sqrt Real.pi)⁻¹ * (2 * (eLpNorm B 2 volume).toReal), by positivity,
    fun {h b} hb hh hη_lt ↦ ?_⟩
  let η : ℝ := h / b; have hη : 0 < η := div_pos hh hb
  have hsob := integral_norm_paperFourierInv_le_of_testFunction
    (contDiff_w1Unit d η) (hasCompactSupport_w1Unit d η)
  have hk1_le : ∫ x : ℝ, |k1 d h b x| ≤ ∫ u : ℝ, ‖paperFourierInv (w1Unit d η) u‖ := by
    have hpt : ∀ x : ℝ, |k1 d h b x| ≤ b⁻¹ * ‖paperFourierInv (w1Unit d η) (b⁻¹ * x)‖ := fun x ↦ by
      refine (show |k1 d h b x| ≤ ‖paperFourierInv (w1 d h b) x‖ from by
        rw [k1_def]; exact Complex.abs_re_le_norm _).trans_eq ?_
      rw [w1_eq_w1Unit d h hb.ne', paperFourierInv_comp_mul_left hb x, norm_mul, norm_inv,
        Complex.norm_real, Real.norm_of_nonneg hb.le, div_eq_inv_mul x b]
    refine (integral_mono (integrable_k1 d h hb).abs
      ((hsob.1.norm.comp_mul_left' (inv_ne_zero hb.ne')).const_mul _) hpt).trans_eq ?_
    rw [integral_const_mul, Measure.integral_comp_mul_left
      (fun u ↦ ‖paperFourierInv (w1Unit d η) u‖) b⁻¹, smul_eq_mul, inv_inv, abs_of_pos hb,
      inv_mul_cancel_left₀ hb.ne']
  have hχ_bd : ∀ u : ℝ, |d.χ u| ≤ 1 := fun u ↦ abs_le.mpr ⟨by linarith [d.χ_nonneg u], d.χ_le_one u⟩
  have hw_bd : ∀ u : ℝ, ‖w1Unit d η u‖ ≤ B u := fun u ↦ by
    by_cases hu : u ∈ Set.Icc (-2 : ℝ) 2
    · have hpoly : |1 + u ^ 2| ≤ 5 := by rw [abs_of_nonneg (by positivity)]; nlinarith [hu.1, hu.2]
      dsimp only [B]; rw [Set.indicator_of_mem hu, w1Unit_def, norm_mul, norm_mul,
        Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
      have hw_le : ‖paperFourier (fun x ↦ (d.k x : ℂ)) (η * u)‖ * |d.χ u| * |1 + u ^ 2| ≤
          M0 * 1 * 5 := by
        gcongr
        · exact norm_paperFourier_k_le d (η * u)
        · exact hχ_bd u
      exact hw_le.trans (le_trans (by ring_nf; rfl) (le_max_left _ _))
    · dsimp only [B]; rw [Set.indicator_of_notMem hu, w1Unit_def,
        d.χ_eq_zero u (lt_abs_of_notMem_Icc hu).le]
      simp
  have hw'_bd : ∀ u : ℝ, ‖deriv (w1Unit d η) u‖ ≤ B u := fun u ↦ by
    by_cases hu : u ∈ Set.Icc (-2 : ℝ) 2
    · have hu2 : |u| ≤ 2 := abs_le.mpr hu
      have hpoly : |1 + u ^ 2| ≤ 5 := by rw [abs_of_nonneg (by positivity)]; nlinarith [hu.1, hu.2]
      have h2u : |2 * u| ≤ 4 := by rw [abs_mul, abs_two]; linarith
      dsimp only [B]; rw [Set.indicator_of_mem hu, deriv_w1Unit]
      refine ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)).trans ?_
      simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hη.le]
      rw [← abs_mul (2 : ℝ) u]
      have hbd : η * ‖deriv (fun s ↦ paperFourier (fun x ↦ (d.k x : ℂ)) s) (η * u)‖ *
            |d.χ u| * |1 + u ^ 2| +
          ‖paperFourier (fun x ↦ (d.k x : ℂ)) (η * u)‖ * |deriv d.χ u| * |1 + u ^ 2| +
          ‖paperFourier (fun x ↦ (d.k x : ℂ)) (η * u)‖ * |d.χ u| * |2 * u| ≤
          (1 / 2) * M1 * 1 * 5 + M0 * Mχ * 5 + M0 * 1 * 4 := by
        gcongr <;> first | exact norm_deriv_paperFourier_k_le d (η * u) |
          exact norm_paperFourier_k_le d (η * u) | exact hχ_bd u | exact hdχ u
      linarith [show (1 / 2 : ℝ) * 5 * M1 + 5 * M0 * Mχ + 4 * M0 ≤ A from le_max_right _ _]
    · have h2 : 2 ≤ |u| := (lt_abs_of_notMem_Icc hu).le
      dsimp only [B]; rw [Set.indicator_of_notMem hu, deriv_w1Unit, d.χ_eq_zero u h2,
        deriv_χ_eq_zero_of_two_le_abs d h2]
      simp
  have hB_ne : eLpNorm B 2 volume ≠ ⊤ := (eLpNorm_indicator_Icc 2 A (by norm_num) hA).1
  have he1 : (eLpNorm (w1Unit d η) 2 volume).toReal ≤ (eLpNorm B 2 volume).toReal :=
    ENNReal.toReal_mono hB_ne
      (eLpNorm_mono_real (contDiff_w1Unit d η).continuous.aestronglyMeasurable hw_bd)
  have he2 : (eLpNorm (deriv (w1Unit d η)) 2 volume).toReal ≤ (eLpNorm B 2 volume).toReal :=
    ENNReal.toReal_mono hB_ne
      (eLpNorm_mono_real (contDiff_one_iff_deriv.mp (contDiff_w1Unit d η)).2.aestronglyMeasurable
        hw'_bd)
  calc ∫ x : ℝ, |k1 d h b x|
      ≤ ∫ u : ℝ, ‖paperFourierInv (w1Unit d η) u‖ := hk1_le
    _ ≤ (Real.sqrt Real.pi)⁻¹ * ((eLpNorm (w1Unit d η) 2 volume).toReal +
          (eLpNorm (deriv (w1Unit d η)) 2 volume).toReal) := hsob.2
    _ ≤ (Real.sqrt Real.pi)⁻¹ * (2 * (eLpNorm B 2 volume).toReal) := by gcongr; linarith

private lemma deriv_paperFourier_k_eq_zero_of_lt_abs (d : AdmissibleDeconvKernel) {t : ℝ}
    (ht : d.Rk < |t|) : deriv (fun s ↦ paperFourier (fun x ↦ (d.k x : ℂ)) s) t = 0 := by
  simpa using Filter.EventuallyEq.deriv_eq
    (Eventually.mono ((isOpen_lt continuous_const continuous_abs).mem_nhds ht)
      fun s hs ↦ d.fourier_k_supp s hs)

private lemma paperFourierInv_deriv_eq {φ : ℝ → ℂ} (hφc : ContDiff ℝ 1 φ)
    (hφs : HasCompactSupport φ) (x : ℝ) :
    paperFourierInv (deriv φ) x = (Complex.I * x) * paperFourierInv φ x := by
  rw [paperFourierInv_eq_fourier, Real.fourier_deriv
    (hφc.continuous.integrable_of_hasCompactSupport hφs) (hφc.differentiable one_ne_zero)
    ((continuous_deriv hφc).integrable_of_hasCompactSupport hφs.deriv),
    paperFourierInv_eq_fourier]
  dsimp only; rw [smul_eq_mul]
  have hpi : ((2 * Real.pi : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  push_cast; field_simp [hpi]

private lemma eLpNorm_paperFourierInv_two {φ : ℝ → ℂ} (hφ1 : Integrable φ)
    (hφ2 : MemLp φ 2 volume) :
    MemLp (paperFourierInv φ) 2 volume ∧
      (eLpNorm (paperFourierInv φ) 2 volume).toReal =
        (Real.sqrt (2 * Real.pi))⁻¹ * (eLpNorm φ 2 volume).toReal := by
  let ψ : ℝ → ℂ := fun t ↦ φ (-t); have hneg := Measure.measurePreserving_neg (volume : Measure ℝ)
  have hψ1 : Integrable ψ := hφ1.comp_neg
  have hψ2 : MemLp ψ 2 volume := hφ2.comp_measurePreserving hneg
  have hF2 : MemLp (𝓕⁻ ψ) 2 volume := hψ1.memLp_fourierInv_two hψ2
  have heLp_F : eLpNorm (𝓕⁻ ψ) 2 volume = eLpNorm φ 2 volume :=
    (hψ1.eLpNorm_fourierInv_two_eq hψ2).trans
      (eLpNorm_comp_measurePreserving hφ2.aestronglyMeasurable hneg)
  let c : ℝ := (2 * Real.pi)⁻¹; have hc : 0 < c := by positivity
  have heq : paperFourierInv φ = fun x : ℝ ↦ (c : ℂ) * 𝓕⁻ ψ (c * x) := funext fun x ↦ by
    dsimp only [ψ, c]; rw [paperFourierInv_eq_fourierInv_neg, div_eq_inv_mul]; push_cast; rfl
  have hPF_sq : (fun x : ℝ ↦ ‖paperFourierInv φ x‖ ^ 2) = fun x ↦ c ^ 2 * ‖𝓕⁻ ψ (c * x)‖ ^ 2 :=
    funext fun x ↦ by
      rw [heq]; dsimp only; rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hc.le, mul_pow]
  have hF_sq := (memLp_two_iff_integrable_sq_norm hF2.aestronglyMeasurable).mp hF2
  have hPF2 : MemLp (paperFourierInv φ) 2 volume :=
    (memLp_two_iff_integrable_sq_norm (continuous_paperFourierInv hφ1).aestronglyMeasurable).mpr
      (hPF_sq ▸ (hF_sq.comp_mul_left' hc.ne').const_mul _)
  have hsq : ∀ {f : ℝ → ℂ}, MemLp f 2 volume →
      ∫ u : ℝ, ‖f u‖ ^ 2 = (eLpNorm f 2 volume).toReal ^ 2 := fun {f} hf ↦ by
    rw [← Lp.norm_toLp f hf, MemLp.norm_toLp_sq]
  have htoReal : (eLpNorm (paperFourierInv φ) 2 volume).toReal ^ 2 =
      ((Real.sqrt (2 * Real.pi))⁻¹ * (eLpNorm φ 2 volume).toReal) ^ 2 := by
    rw [← hsq hPF2, mul_pow, inv_pow, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 2 * Real.pi),
      ← heLp_F, ← hsq hF2, hPF_sq, integral_const_mul,
      Measure.integral_comp_mul_left (fun u ↦ ‖𝓕⁻ ψ u‖ ^ 2) c, smul_eq_mul, abs_inv, abs_of_pos hc]
    dsimp only [c]; field_simp [Real.pi_ne_zero]
  exact ⟨hPF2, (sq_eq_sq₀ ENNReal.toReal_nonneg (by positivity)).mp htoReal⟩

private lemma setIntegral_inv_S2 {η : ℝ} (hη : 0 < η) (hη1 : η < 1) :
    let S2 : Set ℝ := Set.Ico (-1 : ℝ) (-η) ∪ Set.Ioc η 1
    IntegrableOn (fun x : ℝ ↦ |x|⁻¹) S2 ∧ ∫ x in S2, |x|⁻¹ = 2 * |Real.log η| := by
  intro S2
  have hii : IntervalIntegrable (fun x : ℝ ↦ x⁻¹) volume η 1 :=
    intervalIntegrable_inv_iff.mpr (Or.inr fun h0 ↦ by
      rw [Set.uIcc_of_le hη1.le] at h0; linarith [h0.1])
  have hint_Ioc : IntegrableOn (fun x : ℝ ↦ |x|⁻¹) (Set.Ioc η 1) :=
    hii.1.congr_fun (fun x hx ↦ by rw [abs_of_pos (lt_trans hη hx.1)]) measurableSet_Ioc
  have hval_Ioc : ∫ x in Set.Ioc η 1, |x|⁻¹ = |Real.log η| := by
    rw [setIntegral_congr_fun measurableSet_Ioc fun x hx ↦
        congrArg Inv.inv (abs_of_pos (lt_trans hη hx.1)),
      ← intervalIntegral.integral_of_le hη1.le, intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun x hx ↦ Real.hasDerivAt_log (by rw [Set.uIcc_of_le hη1.le] at hx; linarith [hx.1]))
        hii, Real.log_one, zero_sub, ← abs_of_neg (Real.log_neg hη hη1)]
  have hpre : (fun x : ℝ ↦ -x) ⁻¹' Set.Ico (-1 : ℝ) (-η) = Set.Ioc η 1 := by ext x; simp
  have hneg := Measure.measurePreserving_neg (volume : Measure ℝ)
  have hint_Ico : IntegrableOn (fun x : ℝ ↦ |x|⁻¹) (Set.Ico (-1 : ℝ) (-η)) :=
    (hneg.integrableOn_comp_preimage (Homeomorph.neg ℝ).measurableEmbedding).1 <| by
      rw [hpre]; exact hint_Ioc.congr_fun (fun x _ ↦ by simp) measurableSet_Ioc
  have hval_Ico : ∫ x in Set.Ico (-1 : ℝ) (-η), |x|⁻¹ = |Real.log η| := by
    rw [← hneg.setIntegral_preimage_emb (Homeomorph.neg ℝ).measurableEmbedding
      (fun x : ℝ ↦ |x|⁻¹) (Set.Ico (-1 : ℝ) (-η)), hpre]
    simp_rw [abs_neg]; exact hval_Ioc
  exact ⟨hint_Ico.union hint_Ioc, by
    rw [setIntegral_union (Set.disjoint_left.mpr fun x h1 h2 ↦ by linarith [h1.2, h2.1])
      measurableSet_Ioc hint_Ico hint_Ioc, hval_Ico, hval_Ioc, two_mul]⟩

private lemma eLpNorm_inv_S3 :
    let S3 : Set ℝ := (Set.Icc (-1 : ℝ) 1)ᶜ
    MemLp (fun x : ℝ ↦ |x|⁻¹) 2 (volume.restrict S3) ∧
      (eLpNorm (fun x : ℝ ↦ |x|⁻¹) 2 (volume.restrict S3)).toReal = Real.sqrt 2 := by
  intro S3
  have hcongr : Set.EqOn (fun x : ℝ ↦ x ^ (-2 : ℝ)) (fun x : ℝ ↦ ‖|x|⁻¹‖ ^ 2) (Set.Ioi (1 : ℝ)) :=
    fun x hx ↦ by
      have hx1 : 0 < x := lt_trans zero_lt_one hx
      dsimp only
      rw [Real.norm_eq_abs, abs_inv, abs_abs, abs_of_pos hx1, inv_pow,
        Real.rpow_neg hx1.le, Real.rpow_two]
  have hint_Ioi : IntegrableOn (fun x : ℝ ↦ ‖|x|⁻¹‖ ^ 2) (Set.Ioi (1 : ℝ)) :=
    (integrableOn_Ioi_rpow_of_lt (a := (-2 : ℝ)) (by norm_num) zero_lt_one).congr_fun
      hcongr measurableSet_Ioi
  have hval_Ioi : ∫ x in Set.Ioi (1 : ℝ), ‖|x|⁻¹‖ ^ 2 = 1 := by
    rw [← setIntegral_congr_fun measurableSet_Ioi hcongr,
      integral_Ioi_rpow_of_lt (a := (-2 : ℝ)) (by norm_num) zero_lt_one]; norm_num
  have hpre : (fun x : ℝ ↦ -x) ⁻¹' Set.Iio (-1 : ℝ) = Set.Ioi (1 : ℝ) := by ext x; simp
  have hneg := Measure.measurePreserving_neg (volume : Measure ℝ)
  have hint_Iio : IntegrableOn (fun x : ℝ ↦ ‖|x|⁻¹‖ ^ 2) (Set.Iio (-1 : ℝ)) :=
    (hneg.integrableOn_comp_preimage (Homeomorph.neg ℝ).measurableEmbedding).1 <| by
      rw [hpre]; exact hint_Ioi.congr_fun (fun x _ ↦ by simp) measurableSet_Ioi
  have hval_Iio : ∫ x in Set.Iio (-1 : ℝ), ‖|x|⁻¹‖ ^ 2 = 1 := by
    rw [← hneg.setIntegral_preimage_emb (Homeomorph.neg ℝ).measurableEmbedding
      (fun x : ℝ ↦ ‖|x|⁻¹‖ ^ 2) (Set.Iio (-1 : ℝ)), hpre]; simp_rw [abs_neg]; exact hval_Ioi
  have hS3 : S3 = Set.Iio (-1 : ℝ) ∪ Set.Ioi (1 : ℝ) := by
    ext x; simp only [S3, Set.mem_compl_iff, Set.mem_Icc, Set.mem_union, Set.mem_Iio,
      Set.mem_Ioi, not_and_or, not_le]
  have hmem : MemLp (fun x : ℝ ↦ |x|⁻¹) 2 (volume.restrict S3) :=
    (memLp_two_iff_integrable_sq_norm continuous_abs.measurable.inv.aestronglyMeasurable).mpr
      (hS3 ▸ hint_Iio.union hint_Ioi)
  have hsq : (eLpNorm (fun x : ℝ ↦ |x|⁻¹) 2 (volume.restrict S3)).toReal ^ 2 = 2 := by
    rw [← Lp.norm_toLp _ hmem, MemLp.norm_toLp_sq, hS3, setIntegral_union
      (Set.disjoint_left.mpr fun _ h1 h2 ↦ by linarith [Set.mem_Iio.mp h1, Set.mem_Ioi.mp h2])
      measurableSet_Ioi hint_Iio hint_Ioi, hval_Iio, hval_Ioi]; norm_num
  exact ⟨hmem, by rw [← Real.sqrt_sq ENNReal.toReal_nonneg, hsq]⟩

private lemma integral_indicator_Icc_const (R A : ℝ) (hR : 0 ≤ R) :
    Integrable ((Set.Icc (-R) R).indicator (fun _ ↦ A)) ∧
      ∫ u : ℝ, (Set.Icc (-R) R).indicator (fun _ ↦ A) u = 2 * R * A := by
  refine ⟨(integrableOn_const (hs := isCompact_Icc.measure_lt_top.ne)).integrable_indicator
    measurableSet_Icc, ?_⟩
  rw [integral_indicator measurableSet_Icc, setIntegral_const, smul_eq_mul, Measure.real_def,
    Real.volume_Icc, ENNReal.toReal_ofReal (by linarith)]; ring

/-- High-frequency kernel $L^1$ bound (Lemma 4.5, Eq. (11)):
there exists `C₂ ≥ 0` depending only on `d` such that
`∫ x, |K2 d h b x| ≤ C₂ * b ^ 2 * |Real.log (h / b)| * h⁻¹` for `0 < h / b < 1 / 2`. -/
theorem K2_l1_le (d : AdmissibleDeconvKernel) :
    ∃ C₂ : ℝ, 0 ≤ C₂ ∧
      ∀ {h b : ℝ}, 0 < b → 0 < h → h / b < 1 / 2 →
        ∫ x : ℝ, |K2 d h b x| ≤ C₂ * b ^ 2 * |Real.log (h / b)| * h⁻¹ := by
  let M0 : ℝ := ∫ x : ℝ, |d.k x|; let M1 : ℝ := ∫ x : ℝ, |x| * |d.k x|
  have hM0 : 0 ≤ M0 := integral_nonneg fun _ ↦ abs_nonneg _
  have hM1 : 0 ≤ M1 := integral_nonneg fun _ ↦ mul_nonneg (abs_nonneg _) (abs_nonneg _)
  obtain ⟨Mχ, hMχ, hdχ⟩ := exists_bound_deriv_χ d
  let R : ℝ := max d.Rk 1; have hR1 : 1 ≤ R := le_max_right _ _
  have hRRk : d.Rk ≤ R := le_max_left _ _
  let Cq : ℝ := 2 * M1 * R + 3 * M0 * Mχ + 2 * M0; have hCq : 0 ≤ Cq := by positivity
  let C1' : ℝ := 4 * M0 * R ^ 2 / Real.pi; let C2' : ℝ := 2 * R * Cq / Real.pi
  let C3' : ℝ := Cq * Real.sqrt (2 * R / Real.pi)
  refine ⟨(Real.log 2)⁻¹ * (C1' + C3') + C2', by positivity, fun {h b} hb hh hη_lt ↦ ?_⟩
  let η : ℝ := h / b; have hη : 0 < η := div_pos hh hb
  have hη1 : η < 1 := lt_trans hη_lt (by norm_num)
  have hψ_cont : Continuous (ψUnit d η) := (contDiff_ψUnit d η).continuous
  have hψ_supp : HasCompactSupport (ψUnit d η) := hasCompactSupport_ψUnit d hη
  have hψ_int : Integrable (ψUnit d η) := hψ_cont.integrable_of_hasCompactSupport hψ_supp
  have hPF_ψ_int : Integrable (paperFourierInv (ψUnit d η)) :=
    (integral_norm_paperFourierInv_le_of_testFunction (contDiff_ψUnit d η) hψ_supp).1
  have hK2_le : ∫ x : ℝ, |K2 d h b x| ≤ b * ∫ u : ℝ, ‖paperFourierInv (ψUnit d η) u‖ := by
    refine (integral_mono (integrable_K2 d hh hb).abs
      (hPF_ψ_int.norm.comp_mul_left' (inv_ne_zero hb.ne')) fun x ↦ by
        rw [K2_eq_paperFourierInv_ψUnit d hh hb x, show x / b = b⁻¹ * x from div_eq_inv_mul x b]
        exact Complex.abs_re_le_norm _).trans_eq ?_
    rw [Measure.integral_comp_mul_left (fun u ↦ ‖paperFourierInv (ψUnit d η) u‖) b⁻¹,
      smul_eq_mul, inv_inv, abs_of_pos hb]
  let Dη : Set ℝ := Set.Icc (-(R / η)) (R / η); have hRη_nn : 0 ≤ R / η := by positivity
  have hχ_bd : ∀ u : ℝ, |1 - d.χ u| ≤ 1 := fun u ↦ by
    rw [abs_of_nonneg (sub_nonneg.mpr (d.χ_le_one u))]; linarith [d.χ_nonneg u]
  have hinv_bd : ∀ {u : ℝ}, 1 < |u| → |u| ≤ R / η → |u + u⁻¹| ≤ 2 * (R / η) := fun {u} hu1 huR ↦ by
    have hRη1 : 1 ≤ R / η := (one_le_div hη).mpr (by linarith)
    calc |u + u⁻¹| ≤ |u| + |u|⁻¹ := by rw [← abs_inv]; exact abs_add_le u u⁻¹
      _ ≤ R / η + 1 := add_le_add huR (inv_le_one_of_one_le₀ hu1.le)
      _ ≤ 2 * (R / η) := by linarith
  have hψ_L1 : ∫ u : ℝ, ‖ψUnit d η u‖ ≤ (4 * M0 * R ^ 2) * η⁻¹ ^ 2 := by
    obtain ⟨hiD, hvolD⟩ := integral_indicator_Icc_const (R / η) (2 * M0 * R * η⁻¹) hRη_nn
    refine (integral_mono hψ_int.norm hiD fun u ↦ ?_).trans_eq (by rw [hvolD]; ring)
    by_cases hu1 : |u| ≤ 1
    · rw [ψUnit_eq_zero_of_abs_le_one d η hu1, norm_zero]
      exact Set.indicator_nonneg (fun _ _ ↦ by positivity) u
    · have hu_gt : 1 < |u| := lt_of_not_ge hu1
      by_cases huD : u ∈ Dη
      · dsimp only [Dη] at huD ⊢
        rw [Set.indicator_of_mem huD,
          ψUnit_eq_ψAux_of_ne_zero d η (fun h0 ↦ by subst h0; norm_num at hu_gt),
          ψAux_def, norm_mul, norm_mul, norm_mul, Complex.norm_I, one_mul,
          Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
        calc ‖paperFourier (fun x ↦ (d.k x : ℂ)) (η * u)‖ * |1 - d.χ u| * |u + u⁻¹|
            ≤ M0 * 1 * (2 * (R / η)) := by
              gcongr
              · exact norm_paperFourier_k_le d (η * u)
              · exact hχ_bd u
              · exact hinv_bd hu_gt (abs_le.mpr huD)
          _ = 2 * M0 * R * η⁻¹ := by ring
      · have hηu : d.Rk < |η * u| := by
          dsimp only [Dη] at huD
          rw [abs_mul, abs_of_pos hη]
          exact lt_of_le_of_lt hRRk ((div_lt_iff₀' hη).mp (lt_abs_of_notMem_Icc huD))
        rw [Set.indicator_of_notMem huD, ψUnit_def, w2Unit_def, d.fourier_k_supp (η * u) hηu]
        simp
  have hq_bd : ∀ u : ℝ, ‖qUnit d η u‖ ≤ Dη.indicator (fun _ ↦ Cq) u := fun u ↦ by
    by_cases hu1 : |u| ≤ 1
    · rw [qUnit_def, ite_eq_left hu1, norm_zero]
      exact Set.indicator_nonneg (fun _ _ ↦ hCq) u
    · have hu_gt : 1 < |u| := lt_of_not_ge hu1
      by_cases huD : u ∈ Dη
      · have hinv2 : |1 - u⁻¹ ^ 2| ≤ 2 := by
          have : u⁻¹ ^ 2 ≤ 1 := by
            rw [inv_pow, ← sq_abs]; exact inv_le_one_of_one_le₀ (by nlinarith)
          rw [abs_of_nonneg (by linarith)]; linarith [sq_nonneg u⁻¹]
        have hmid : ‖paperFourier (fun x ↦ (d.k x : ℂ)) (η * u) *
            ((-deriv d.χ u : ℝ) : ℂ) * ((u + u⁻¹ : ℝ) : ℂ)‖ ≤ 3 * M0 * Mχ := by
          by_cases hu2 : 2 ≤ |u|
          · rw [deriv_χ_eq_zero_of_two_le_abs d hu2]; norm_num; positivity
          · have hinv_2 : |u + u⁻¹| ≤ 3 := by
              calc |u + u⁻¹| ≤ |u| + |u|⁻¹ := by rw [← abs_inv]; exact abs_add_le u u⁻¹
                _ ≤ 2 + 1 := add_le_add (not_le.mp hu2).le (inv_le_one_of_one_le₀ hu_gt.le)
                _ = 3 := by norm_num
            simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_neg]
            have hmid' : ‖paperFourier (fun x ↦ (d.k x : ℂ)) (η * u)‖ *
                |deriv d.χ u| * |u + u⁻¹| ≤ M0 * Mχ * 3 := by
              gcongr
              · exact norm_paperFourier_k_le d (η * u)
              · exact hdχ u
            exact hmid'.trans_eq (by ring)
        dsimp only [Dη] at huD ⊢
        rw [Set.indicator_of_mem huD, qUnit_def, ite_eq_right hu1, qAux_def, norm_mul,
          Complex.norm_I, one_mul]
        refine ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)).trans ?_
        have ht1 : ‖(η : ℂ) * deriv (fun s ↦ paperFourier (fun x ↦ (d.k x : ℂ)) s) (η * u) *
            ((1 - d.χ u : ℝ) : ℂ) * ((u + u⁻¹ : ℝ) : ℂ)‖ ≤ 2 * M1 * R := by
          simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hη.le]
          have ht1' : η * ‖deriv (fun s ↦ paperFourier (fun x ↦ (d.k x : ℂ)) s) (η * u)‖ *
              |1 - d.χ u| * |u + u⁻¹| ≤ η * M1 * 1 * (2 * (R / η)) := by
            gcongr
            · exact norm_deriv_paperFourier_k_le d (η * u)
            · exact hχ_bd u
            · exact hinv_bd hu_gt (abs_le.mpr huD)
          exact ht1'.trans_eq (by field_simp [hη.ne'])
        have ht3 : ‖paperFourier (fun x ↦ (d.k x : ℂ)) (η * u) *
            ((1 - d.χ u : ℝ) : ℂ) * ((1 - u⁻¹ ^ 2 : ℝ) : ℂ)‖ ≤ 2 * M0 := by
          simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs]
          have ht3' : ‖paperFourier (fun x ↦ (d.k x : ℂ)) (η * u)‖ *
              |1 - d.χ u| * |1 - u⁻¹ ^ 2| ≤ M0 * 1 * 2 := by
            gcongr
            · exact norm_paperFourier_k_le d (η * u)
            · exact hχ_bd u
          exact ht3'.trans_eq (by ring)
        linarith
      · have hηu : d.Rk < |η * u| := by
          dsimp only [Dη] at huD
          rw [abs_mul, abs_of_pos hη]
          exact lt_of_le_of_lt hRRk ((div_lt_iff₀' hη).mp (lt_abs_of_notMem_Icc huD))
        rw [Set.indicator_of_notMem huD, qUnit_def, ite_eq_right hu1, qAux_def,
          d.fourier_k_supp (η * u) hηu, deriv_paperFourier_k_eq_zero_of_lt_abs d hηu]
        simp
  have hderiv_ψ : deriv (ψUnit d η) = qUnit d η := funext fun u ↦ (hasDerivAt_ψUnit d η u).deriv
  have hq_cont : Continuous (qUnit d η) := continuous_qUnit d η
  have hq_supp : HasCompactSupport (qUnit d η) := hderiv_ψ ▸ hψ_supp.deriv
  have hq_int : Integrable (qUnit d η) := hq_cont.integrable_of_hasCompactSupport hq_supp
  have hq_L1 : ∫ u : ℝ, ‖qUnit d η u‖ ≤ 2 * R * Cq * η⁻¹ := by
    obtain ⟨hiD, hvolD⟩ := integral_indicator_Icc_const (R / η) Cq hRη_nn
    exact (integral_mono hq_int.norm hiD hq_bd).trans_eq (by rw [hvolD]; ring)
  have hq_eLp2 : (eLpNorm (qUnit d η) 2 volume).toReal ≤ Cq * Real.sqrt (2 * R * η⁻¹) := by
    obtain ⟨hD_ne, hD_val⟩ := eLpNorm_indicator_Icc (R / η) Cq hRη_nn hCq
    refine (ENNReal.toReal_mono hD_ne
      (eLpNorm_mono_real hq_cont.aestronglyMeasurable hq_bd)).trans_eq ?_
    rw [hD_val, div_eq_inv_mul]; congr 2; ring
  have hPF_q_deriv : ∀ x : ℝ,
      paperFourierInv (qUnit d η) x = (Complex.I * x) * paperFourierInv (ψUnit d η) x :=
    fun x ↦ hderiv_ψ ▸ paperFourierInv_deriv_eq (contDiff_ψUnit d η) hψ_supp x
  have hPF_Linf : ∀ {φ : ℝ → ℂ} (hφ : Integrable φ) {B : ℝ},
      (∫ u : ℝ, ‖φ u‖) ≤ B → ∀ x : ℝ, ‖paperFourierInv φ x‖ ≤ (2 * Real.pi)⁻¹ * B :=
    fun {φ} hφ {B} hB x ↦ by
      rw [paperFourierInv_def, norm_mul, norm_inv, Complex.norm_real,
        Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]
      refine mul_le_mul_of_nonneg_left ((norm_integral_le_integral_norm _).trans ?_) (by positivity)
      exact (integral_mono (integrable_exp_neg_I_mul hφ x).norm hφ.norm fun u ↦ by
        rw [norm_mul, norm_exp_neg_I_mul, one_mul]).trans hB
  let S1 : Set ℝ := Set.Icc (-η) η; let S2 : Set ℝ := Set.Ico (-1 : ℝ) (-η) ∪ Set.Ioc η 1
  let B1 : Set ℝ := Set.Icc (-1 : ℝ) 1; let S3 : Set ℝ := B1ᶜ
  have hI1 : ∫ x in S1, ‖paperFourierInv (ψUnit d η) x‖ ≤ C1' * η⁻¹ := by
    refine (setIntegral_mono_on hPF_ψ_int.norm.integrableOn
      (integrableOn_const (hs := isCompact_Icc.measure_lt_top.ne)) measurableSet_Icc
      fun x _ ↦ hPF_Linf hψ_int hψ_L1 x).trans_eq ?_
    rw [setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Icc,
      show η - -η = 2 * η by ring, ENNReal.toReal_ofReal (by linarith)]
    dsimp only [C1']; field_simp [Real.pi_ne_zero, hη.ne']
  have hI2 : ∫ x in S2, ‖paperFourierInv (ψUnit d η) x‖ ≤ C2' * |Real.log η| * η⁻¹ := by
    obtain ⟨hS2_int, hS2_val⟩ := setIntegral_inv_S2 hη hη1
    refine (setIntegral_mono_on hPF_ψ_int.norm.integrableOn
      (hS2_int.const_mul ((2 * Real.pi)⁻¹ * (2 * R * Cq * η⁻¹)))
      (measurableSet_Ico.union measurableSet_Ioc) fun x hx ↦ ?_).trans_eq (by
        rw [integral_const_mul, hS2_val]; dsimp only [C2']; field_simp [Real.pi_ne_zero])
    have hx_ne : x ≠ 0 := by rcases hx with h | h <;> [linarith [h.2]; linarith [h.1]]
    have hn := congrArg norm (hPF_q_deriv x)
    rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs] at hn
    rw [show ‖paperFourierInv (ψUnit d η) x‖ = |x|⁻¹ * ‖paperFourierInv (qUnit d η) x‖ by
      rw [hn, ← mul_assoc, inv_mul_cancel₀ (abs_ne_zero.mpr hx_ne), one_mul], mul_comm]
    exact mul_le_mul_of_nonneg_right (hPF_Linf hq_int hq_L1 x) (inv_nonneg.mpr (abs_nonneg x))
  have hI3 : ∫ x in S3, ‖paperFourierInv (ψUnit d η) x‖ ≤ C3' * (Real.sqrt η)⁻¹ := by
    obtain ⟨hw_mem, hw_norm⟩ := eLpNorm_inv_S3
    obtain ⟨hq2_mem, hq2_norm⟩ :=
      eLpNorm_paperFourierInv_two hq_int (hq_cont.memLp_of_hasCompactSupport hq_supp)
    let v : ℝ → ℝ := fun x ↦ ‖paperFourierInv (qUnit d η) x‖
    have hv_mem : MemLp v 2 (volume.restrict S3) := hq2_mem.norm.restrict S3
    have hprod_int : Integrable (fun x : ℝ ↦ |x|⁻¹ * v x) (volume.restrict S3) :=
      hw_mem.integrable_mul hv_mem
    have hcongr_S3 : Set.EqOn (fun x : ℝ ↦ ‖paperFourierInv (ψUnit d η) x‖)
        (fun x : ℝ ↦ |x|⁻¹ * v x) S3 := fun x hx ↦ by
      have hx_ne : x ≠ 0 := fun h0 ↦ hx (by subst h0; simp [B1])
      have hn := congrArg norm (hPF_q_deriv x)
      rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs] at hn
      dsimp only [v]; rw [hn, ← mul_assoc, inv_mul_cancel₀ (abs_ne_zero.mpr hx_ne), one_mul]
    have heLp_eq : ∫ x in S3, ‖paperFourierInv (ψUnit d η) x‖ =
        (eLpNorm ((fun x : ℝ ↦ |x|⁻¹) • v) 1 (volume.restrict S3)).toReal := by
      rw [setIntegral_congr_fun measurableSet_Icc.compl hcongr_S3,
        show ((fun x : ℝ ↦ |x|⁻¹) • v) = fun x : ℝ ↦ |x|⁻¹ * v x from rfl,
        eLpNorm_one_eq_lintegral_eNorm hprod_int.aestronglyMeasurable,
        ← ofReal_integral_norm_eq_lintegral_eNorm hprod_int,
        ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ norm_nonneg _)]
      exact setIntegral_congr_fun measurableSet_Icc.compl fun x _ ↦
        (Real.norm_of_nonneg (mul_nonneg (inv_nonneg.mpr (abs_nonneg _)) (norm_nonneg _))).symm
    have hv_le : (eLpNorm v 2 (volume.restrict S3)).toReal ≤
        (Real.sqrt (2 * Real.pi))⁻¹ * (Cq * Real.sqrt (2 * R * η⁻¹)) := by
      refine (ENNReal.toReal_mono hq2_mem.norm.eLpNorm_ne_top
        (eLpNorm_mono_measure _ Measure.restrict_le_self)).trans ?_
      rw [eLpNorm_norm _ hq2_mem.aestronglyMeasurable, hq2_norm]
      exact mul_le_mul_of_nonneg_left hq_eLp2 (by positivity)
    rw [heLp_eq]
    calc (eLpNorm ((fun x : ℝ ↦ |x|⁻¹) • v) 1 (volume.restrict S3)).toReal
        ≤ (eLpNorm (fun x : ℝ ↦ |x|⁻¹) 2 (volume.restrict S3) *
            eLpNorm v 2 (volume.restrict S3)).toReal :=
          ENNReal.toReal_mono (ENNReal.mul_ne_top hw_mem.eLpNorm_ne_top hv_mem.eLpNorm_ne_top)
            (eLpNorm_smul_le_mul_eLpNorm hw_mem.aestronglyMeasurable hv_mem.aestronglyMeasurable)
      _ = Real.sqrt 2 * (eLpNorm v 2 (volume.restrict S3)).toReal := by
          rw [ENNReal.toReal_mul, hw_norm]
      _ ≤ Real.sqrt 2 * ((Real.sqrt (2 * Real.pi))⁻¹ * (Cq * Real.sqrt (2 * R * η⁻¹))) := by gcongr
      _ = C3' * (Real.sqrt η)⁻¹ := by
          dsimp only [C3']
          rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity), Real.sqrt_inv,
            mul_inv, Real.sqrt_div (by positivity : (0 : ℝ) ≤ 2 * R)]
          have hs2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
          field_simp [hs2]
  have hB1_eq : B1 = S1 ∪ S2 := by
    ext x; simp only [B1, S1, S2, Set.mem_union, Set.mem_Icc, Set.mem_Ico, Set.mem_Ioc]
    constructor
    · rintro ⟨hx1, hx2⟩
      rcases le_or_gt |x| η with h1 | h1
      · exact Or.inl (abs_le.mp h1)
      · exact Or.inr ((lt_abs.mp h1).elim (fun hgt ↦ Or.inr ⟨hgt, hx2⟩)
          fun hneg ↦ Or.inl ⟨hx1, by linarith⟩)
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩) <;> constructor <;> linarith
  have hsplit : ∫ u : ℝ, ‖paperFourierInv (ψUnit d η) u‖ =
      (∫ u in S1, ‖paperFourierInv (ψUnit d η) u‖) +
      (∫ u in S2, ‖paperFourierInv (ψUnit d η) u‖) +
      (∫ u in S3, ‖paperFourierInv (ψUnit d η) u‖) := by
    rw [← integral_add_compl measurableSet_Icc hPF_ψ_int.norm]
    congr 1; rw [show Set.Icc (-1 : ℝ) 1 = S1 ∪ S2 from hB1_eq]
    exact setIntegral_union (Set.disjoint_left.mpr fun x h1 h2 ↦ by
      rcases h2 with h2 | h2 <;> [linarith [h1.1, h2.2]; linarith [h1.2, h2.1]])
      (measurableSet_Ico.union measurableSet_Ioc) hPF_ψ_int.norm.integrableOn
      hPF_ψ_int.norm.integrableOn
  have hlog_ge : 1 ≤ (Real.log 2)⁻¹ * |Real.log η| := by
    rw [← div_eq_inv_mul, one_le_div (Real.log_pos (by norm_num)),
      abs_of_neg (Real.log_neg hη hη1), ← Real.log_inv]
    exact Real.log_le_log (by norm_num) ((le_inv_comm₀ (by norm_num) hη).mpr (by linarith))
  have hsqrt_le : (Real.sqrt η)⁻¹ ≤ η⁻¹ := by
    rw [← Real.sqrt_inv]
    exact (Real.sqrt_le_sqrt (by nlinarith [(one_le_inv₀ hη).mpr hη1.le])).trans_eq
      (Real.sqrt_sq (inv_nonneg.mpr hη.le))
  have hunit_le : ∫ u : ℝ, ‖paperFourierInv (ψUnit d η) u‖ ≤
      ((Real.log 2)⁻¹ * (C1' + C3') + C2') * |Real.log η| * η⁻¹ := by
    have h13 : (C1' + C3') * η⁻¹ ≤ (Real.log 2)⁻¹ * (C1' + C3') * |Real.log η| * η⁻¹ := by
      have : 0 ≤ C1' + C3' := by positivity
      calc (C1' + C3') * η⁻¹ = (C1' + C3') * 1 * η⁻¹ := by ring
        _ ≤ (C1' + C3') * ((Real.log 2)⁻¹ * |Real.log η|) * η⁻¹ := by gcongr
        _ = (Real.log 2)⁻¹ * (C1' + C3') * |Real.log η| * η⁻¹ := by ring
    have h3 : C3' * (Real.sqrt η)⁻¹ ≤ C3' * η⁻¹ := by gcongr
    calc ∫ u : ℝ, ‖paperFourierInv (ψUnit d η) u‖
        = (∫ u in S1, ‖paperFourierInv (ψUnit d η) u‖) +
            (∫ u in S2, ‖paperFourierInv (ψUnit d η) u‖) +
            (∫ u in S3, ‖paperFourierInv (ψUnit d η) u‖) := hsplit
      _ ≤ C1' * η⁻¹ + C2' * |Real.log η| * η⁻¹ + C3' * (Real.sqrt η)⁻¹ := by gcongr
      _ ≤ C1' * η⁻¹ + C2' * |Real.log η| * η⁻¹ + C3' * η⁻¹ := by gcongr
      _ = (C1' + C3') * η⁻¹ + C2' * |Real.log η| * η⁻¹ := by ring
      _ ≤ (Real.log 2)⁻¹ * (C1' + C3') * |Real.log η| * η⁻¹ +
            C2' * |Real.log η| * η⁻¹ := by gcongr
      _ = ((Real.log 2)⁻¹ * (C1' + C3') + C2') * |Real.log η| * η⁻¹ := by ring
  exact hK2_le.trans ((mul_le_mul_of_nonneg_left hunit_le hb.le).trans_eq (by
    dsimp only [η]; field_simp [hb.ne', hh.ne']))

end FrequencyBounds

end Papers.arxiv_2608_25997
