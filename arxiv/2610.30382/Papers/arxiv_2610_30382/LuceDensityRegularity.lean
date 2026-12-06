module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jacopo Borga, Victor Dubach, "The longest
   increasing subsequences of Luce permutations and permutons", arXiv:2610.30382,
   https://arxiv.org/abs/2610.30382. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_30382.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Order.LiminfLimsup
import Papers.arxiv_2610_30382.AppendixLemmas
import Papers.arxiv_2610_30382.ExponentialAndLuce
import Papers.arxiv_2610_30382.GrowthRate
import Papers.arxiv_2610_30382.GrowthRatePsi
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.Order.LiminfLimsup

/-!
# Regularity of the Luce Density and Tail LIS Estimates

This module formalizes the analytic regularity of the Luce permuton density $\rho_f$ on compact
subsquares $[0, \gamma]^2$ and Step 1 of the proof of Theorem 3.13 from Borga and Dubach,
*The longest increasing subsequences of Luce permutations and permutons* (`arXiv:2610.30382`):

* `luceDensity_contDiffOn_and_pos`: $\rho_f \in C^1([0, \gamma]^2)$ and $\inf_{[0,\gamma]^2} \rho_f
  > 0$ for every $\gamma \in (0, 1)$ when $f \in C^1([0, 1))$ is positive and non-increasing.
* `tailSet`, `tailSqrtSum`, `tail_levelMeasure_sum_tendsto_zero`: vanishing of the tail level-set
  sum $\sum_{k \ge k_\varepsilon} \sqrt{\mathrm{Leb}(A_k \cap [1 - \varepsilon, 1))}$ as
  $\varepsilon \to 0^+$.
* `discrete_tail_lis_expectation_limsup_le` and `continuous_tail_lis_expectation_limsup_le`:
  asymptotic upper bounds on $\mathbb{E}[\mathrm{LIS}(\tau_n^{[n_\varepsilon, n]})] / \sqrt{n}$
  and $\mathbb{E}[\mathrm{LIS}(\sigma_n^{[n_\varepsilon, n]})] / \sqrt{n}$.
* `summable_sqrt_levelMeasure_of_asymp_sqrt`: deduction of $\sum_k \sqrt{p_k} < \infty$ from
  $\mathbb{E}[\mathrm{LIS}(\tau_n)] \asymp \sqrt{n}$.
-/

public section

namespace Papers.arxiv_2610_30382

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology BigOperators

/-! ### Section 1: Regularity and Positivity of `luceDensity f` on `[0, γ] × [0, γ]` -/

private noncomputable def luceDenom (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..1, f t * Real.exp (-x * f t)

private lemma luceCdf_eq_Ioo (f : ℝ → ℝ) (x : ℝ) :
    luceCdf f x = 1 - ∫ t in Ioo (0 : ℝ) 1, Real.exp (-x * f t) := by
  rw [luceCdf_def, intervalIntegral.integral_of_le zero_le_one,
    setIntegral_congr_set Ioo_ae_eq_Ioc.symm]

private lemma luceDenom_eq_Ioo (f : ℝ → ℝ) (x : ℝ) :
    luceDenom f x = ∫ t in Ioo (0 : ℝ) 1, f t * Real.exp (-x * f t) := by
  rw [luceDenom, intervalIntegral.integral_of_le zero_le_one,
    setIntegral_congr_set Ioo_ae_eq_Ioc.symm]

private lemma luceDensity_eq_div_luceDenom (f : ℝ → ℝ) (p : ℝ × ℝ) :
    luceDensity f p =
      (f p.1 * Real.exp (-f p.1 * luceCdfInv f p.2)) / luceDenom f (luceCdfInv f p.2) := by
  rw [luceDensity_def, luceDenom]
  congr 1
  exact intervalIntegral.integral_congr fun t _ ↦ by ring_nf

private lemma f_bounds_on_Ioo {f : ℝ → ℝ} (hf_pos : ∀ t ∈ Ico (0 : ℝ) 1, 0 < f t)
    (hf_anti : AntitoneOn f (Ico (0 : ℝ) 1)) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    0 < f t ∧ f t ≤ f 0 :=
  ⟨hf_pos t (Ioo_subset_Ico_self ht),
    hf_anti (left_mem_Ico.mpr zero_lt_one) (Ioo_subset_Ico_self ht) ht.1.le⟩

private lemma exp_neg_mul_le_of_ball {f : ℝ → ℝ} (hf_pos : ∀ t ∈ Ico (0 : ℝ) 1, 0 < f t)
    (hf_anti : AntitoneOn f (Ico (0 : ℝ) 1)) {x₀ z t : ℝ} (hz : z ∈ Metric.ball x₀ 1)
    (ht : t ∈ Ioo (0 : ℝ) 1) :
    Real.exp (-z * f t) ≤ Real.exp ((|x₀| + 1) * f 0) := by
  obtain ⟨hft_pos, hft_le⟩ := f_bounds_on_Ioo hf_pos hf_anti ht
  rw [Metric.mem_ball, Real.dist_eq] at hz
  have hz_abs : |z| ≤ |x₀| + 1 := by
    have := abs_sub_abs_le_abs_sub z x₀; linarith
  have hneg : -z * f t ≤ (|x₀| + 1) * f 0 := by
    calc
      -z * f t ≤ |z| * f t :=
        mul_le_mul_of_nonneg_right (neg_le_abs z) hft_pos.le
      _ ≤ (|x₀| + 1) * f 0 :=
        mul_le_mul hz_abs hft_le hft_pos.le (by positivity)
  exact Real.exp_le_exp.mpr hneg

private lemma integrableOn_exp_all {f : ℝ → ℝ} (hf_cont : ContinuousOn f (Ioo (0 : ℝ) 1))
    (hf_pos : ∀ t ∈ Ico (0 : ℝ) 1, 0 < f t) (hf_anti : AntitoneOn f (Ico (0 : ℝ) 1)) (x : ℝ) :
    IntegrableOn (fun t ↦ Real.exp (-x * f t)) (Ioo (0 : ℝ) 1) := by
  have haesm : AEStronglyMeasurable (fun t ↦ Real.exp (-x * f t))
      (volume.restrict (Ioo (0 : ℝ) 1)) :=
    (Real.continuous_exp.comp_continuousOn
      (continuousOn_const.mul hf_cont)).aestronglyMeasurable measurableSet_Ioo
  refine Integrable.mono'
    (integrableOn_const (C := Real.exp ((|x| + 1) * f 0)) (hs := measure_Ioo_lt_top.ne))
    haesm ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  exact exp_neg_mul_le_of_ball hf_pos hf_anti (Metric.mem_ball_self zero_lt_one) ht

private lemma integrableOn_mul_exp_all {f : ℝ → ℝ} (hf_cont : ContinuousOn f (Ioo (0 : ℝ) 1))
    (hf_pos : ∀ t ∈ Ico (0 : ℝ) 1, 0 < f t) (hf_anti : AntitoneOn f (Ico (0 : ℝ) 1)) (x : ℝ) :
    IntegrableOn (fun t ↦ f t * Real.exp (-x * f t)) (Ioo (0 : ℝ) 1) := by
  have haesm : AEStronglyMeasurable (fun t ↦ f t * Real.exp (-x * f t))
      (volume.restrict (Ioo (0 : ℝ) 1)) :=
    (hf_cont.mul (Real.continuous_exp.comp_continuousOn
      (continuousOn_const.mul hf_cont))).aestronglyMeasurable measurableSet_Ioo
  refine Integrable.mono'
    (integrableOn_const (C := f 0 * Real.exp ((|x| + 1) * f 0)) (hs := measure_Ioo_lt_top.ne))
    haesm ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  obtain ⟨hft_pos, hft_le⟩ := f_bounds_on_Ioo hf_pos hf_anti ht
  rw [Real.norm_eq_abs, abs_of_pos (mul_pos hft_pos (Real.exp_pos _))]
  exact mul_le_mul hft_le
    (exp_neg_mul_le_of_ball hf_pos hf_anti (Metric.mem_ball_self zero_lt_one) ht)
    (Real.exp_pos _).le (hf_pos 0 (left_mem_Ico.mpr zero_lt_one)).le

private lemma hasDerivAt_luceCdf_all {f : ℝ → ℝ} (hf_cont : ContinuousOn f (Ioo (0 : ℝ) 1))
    (hf_pos : ∀ t ∈ Ico (0 : ℝ) 1, 0 < f t) (hf_anti : AntitoneOn f (Ico (0 : ℝ) 1)) (x : ℝ) :
    HasDerivAt (luceCdf f) (luceDenom f x) x := by
  rw [show luceCdf f = fun z ↦ 1 - ∫ t in Ioo (0 : ℝ) 1, Real.exp (-z * f t) from
    funext (luceCdf_eq_Ioo f)]
  have hderiv : HasDerivAt (fun z ↦ ∫ t in Ioo (0 : ℝ) 1, Real.exp (-z * f t))
      (∫ t in Ioo (0 : ℝ) 1, -(f t * Real.exp (-x * f t))) x := by
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := fun z t ↦ Real.exp (-z * f t))
      (F' := fun z t ↦ -(f t * Real.exp (-z * f t)))
      (bound := fun _ ↦ f 0 * Real.exp ((|x| + 1) * f 0))
      (Metric.ball_mem_nhds x zero_lt_one)
      (Eventually.of_forall fun z ↦
        (Real.continuous_exp.comp_continuousOn
          (continuousOn_const.mul hf_cont)).aestronglyMeasurable measurableSet_Ioo)
      (integrableOn_exp_all hf_cont hf_pos hf_anti x)
      ((hf_cont.mul (Real.continuous_exp.comp_continuousOn
        (continuousOn_const.mul hf_cont))).neg.aestronglyMeasurable measurableSet_Ioo)
      ?_ (integrableOn_const (hs := measure_Ioo_lt_top.ne)) ?_).2
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht z hz
      obtain ⟨hft_pos, hft_le⟩ := f_bounds_on_Ioo hf_pos hf_anti ht
      rw [norm_neg, Real.norm_eq_abs, abs_of_pos (mul_pos hft_pos (Real.exp_pos _))]
      exact mul_le_mul hft_le (exp_neg_mul_le_of_ball hf_pos hf_anti hz ht)
        (Real.exp_pos _).le (hf_pos 0 (left_mem_Ico.mpr zero_lt_one)).le
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t _ z _
      have h1 : HasDerivAt (fun u : ℝ ↦ -u * f t) (-f t) z := by
        simpa using ((hasDerivAt_id z).neg).mul_const (f t)
      convert h1.exp using 1; ring
  convert (hasDerivAt_const x (1 : ℝ)).sub hderiv using 1
  rw [luceDenom_eq_Ioo, integral_neg, zero_sub, neg_neg]

private lemma contDiff_one_luceDenom {f : ℝ → ℝ} (hf_cont : ContinuousOn f (Ioo (0 : ℝ) 1))
    (hf_pos : ∀ t ∈ Ico (0 : ℝ) 1, 0 < f t) (hf_anti : AntitoneOn f (Ico (0 : ℝ) 1)) :
    ContDiff ℝ 1 (luceDenom f) := by
  let H : ℝ → ℝ := fun x ↦ -∫ t in Ioo (0 : ℝ) 1, (f t) ^ 2 * Real.exp (-x * f t)
  have hf0_pos : 0 < f 0 := hf_pos 0 (left_mem_Ico.mpr zero_lt_one)
  have hderiv : ∀ x : ℝ, HasDerivAt (luceDenom f) (H x) x := fun x ↦ by
    rw [show luceDenom f = fun z ↦ ∫ t in Ioo (0 : ℝ) 1, f t * Real.exp (-z * f t) from
      funext (luceDenom_eq_Ioo f)]
    have hd : HasDerivAt (fun z ↦ ∫ t in Ioo (0 : ℝ) 1, f t * Real.exp (-z * f t))
        (∫ t in Ioo (0 : ℝ) 1, -((f t) ^ 2 * Real.exp (-x * f t))) x := by
      refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
        (F := fun z t ↦ f t * Real.exp (-z * f t))
        (F' := fun z t ↦ -((f t) ^ 2 * Real.exp (-z * f t)))
        (bound := fun _ ↦ (f 0) ^ 2 * Real.exp ((|x| + 1) * f 0))
        (Metric.ball_mem_nhds x zero_lt_one)
        (Eventually.of_forall fun z ↦
          (hf_cont.mul (Real.continuous_exp.comp_continuousOn
            (continuousOn_const.mul hf_cont))).aestronglyMeasurable measurableSet_Ioo)
        (integrableOn_mul_exp_all hf_cont hf_pos hf_anti x)
        (((hf_cont.pow 2).mul (Real.continuous_exp.comp_continuousOn
          (continuousOn_const.mul hf_cont))).neg.aestronglyMeasurable measurableSet_Ioo)
        ?_ (integrableOn_const (hs := measure_Ioo_lt_top.ne)) ?_).2
      · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht z hz
        obtain ⟨hft_pos, hft_le⟩ := f_bounds_on_Ioo hf_pos hf_anti ht
        rw [norm_neg, Real.norm_eq_abs, abs_of_pos (mul_pos (pow_pos hft_pos 2) (Real.exp_pos _))]
        exact mul_le_mul (pow_le_pow_left₀ hft_pos.le hft_le 2)
          (exp_neg_mul_le_of_ball hf_pos hf_anti hz ht)
          (Real.exp_pos _).le (pow_nonneg hf0_pos.le 2)
      · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t _ z _
        have h1 : HasDerivAt (fun u : ℝ ↦ -u * f t) (-f t) z := by
          simpa using ((hasDerivAt_id z).neg).mul_const (f t)
        convert h1.exp.const_mul (f t) using 1; ring
    convert hd using 1
    dsimp only [H]; rw [integral_neg]
  have hH_cont : Continuous H := by
    rw [continuous_iff_continuousAt]
    intro x₀
    dsimp only [H]
    refine ContinuousAt.neg ?_
    refine continuousAt_of_dominated
      (bound := fun _ ↦ (f 0) ^ 2 * Real.exp ((|x₀| + 1) * f 0))
      (Eventually.of_forall fun z ↦
        ((hf_cont.pow 2).mul (Real.continuous_exp.comp_continuousOn
          (continuousOn_const.mul hf_cont))).aestronglyMeasurable measurableSet_Ioo)
      ?_ (integrableOn_const (hs := measure_Ioo_lt_top.ne))
      (Eventually.of_forall fun t ↦ by fun_prop)
    filter_upwards [Metric.ball_mem_nhds x₀ zero_lt_one] with z hz
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    obtain ⟨hft_pos, hft_le⟩ := f_bounds_on_Ioo hf_pos hf_anti ht
    rw [Real.norm_eq_abs, abs_of_pos (mul_pos (pow_pos hft_pos 2) (Real.exp_pos _))]
    exact mul_le_mul (pow_le_pow_left₀ hft_pos.le hft_le 2)
      (exp_neg_mul_le_of_ball hf_pos hf_anti hz ht)
      (Real.exp_pos _).le (pow_nonneg hf0_pos.le 2)
  rw [contDiff_one_iff_deriv]
  refine ⟨fun x ↦ (hderiv x).differentiableAt, ?_⟩
  have hdeq : deriv (luceDenom f) = H := funext fun x ↦ (hderiv x).deriv
  rwa [hdeq]

private lemma luceDenom_pos_all {f : ℝ → ℝ} (hf_cont : ContinuousOn f (Ioo (0 : ℝ) 1))
    (hf_pos : ∀ t ∈ Ico (0 : ℝ) 1, 0 < f t) (hf_anti : AntitoneOn f (Ico (0 : ℝ) 1)) (x : ℝ) :
    0 < luceDenom f x := by
  rw [luceDenom_eq_Ioo]
  have hnn : 0 ≤ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] fun t ↦ f t * Real.exp (-x * f t) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    exact (mul_pos (hf_pos t (Ioo_subset_Ico_self ht)) (Real.exp_pos _)).le
  rw [setIntegral_pos_iff_support_of_nonneg_ae hnn
    (integrableOn_mul_exp_all hf_cont hf_pos hf_anti x)]
  have hsub : Ioo (0 : ℝ) 1 ⊆
      Function.support (fun t ↦ f t * Real.exp (-x * f t)) ∩ Ioo (0 : ℝ) 1 :=
    fun t ht ↦ ⟨(mul_pos (hf_pos t (Ioo_subset_Ico_self ht)) (Real.exp_pos _)).ne', ht⟩
  calc
    (0 : ℝ≥0∞) < volume (Ioo (0 : ℝ) 1) := by rw [Real.volume_Ioo]; norm_num
    _ ≤ _ := measure_mono hsub

private lemma tendsto_luceCdf_atTop_of_cont {f : ℝ → ℝ} (hf_cont : ContinuousOn f (Ioo (0 : ℝ) 1))
    (hf_pos : ∀ t ∈ Ico (0 : ℝ) 1, 0 < f t) :
    Tendsto (luceCdf f) atTop (𝓝 1) := by
  rw [show luceCdf f = fun x ↦ 1 - ∫ t in Ioo (0 : ℝ) 1, Real.exp (-x * f t) from
    funext (luceCdf_eq_Ioo f)]
  have hzero : Tendsto (fun x : ℝ ↦ ∫ t in Ioo (0 : ℝ) 1, Real.exp (-x * f t)) atTop (𝓝 0) := by
    conv_rhs => rw [show (0 : ℝ) = ∫ _t in Ioo (0 : ℝ) 1, (0 : ℝ) by simp]
    refine tendsto_integral_filter_of_dominated_convergence (l := (atTop : Filter ℝ))
      (fun _ ↦ (1 : ℝ))
      (Eventually.of_forall fun x ↦
        (Real.continuous_exp.comp_continuousOn
          (continuousOn_const.mul hf_cont)).aestronglyMeasurable measurableSet_Ioo)
      ?_ (integrableOn_const (C := (1 : ℝ)) (hs := measure_Ioo_lt_top.ne)) ?_
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_one_iff.mpr (by nlinarith [hf_pos t (Ioo_subset_Ico_self ht)])
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      have hneg : Tendsto (fun x : ℝ ↦ -x * f t) atTop atBot := by
        simpa [neg_mul] using tendsto_id.atTop_mul_const (hf_pos t (Ioo_subset_Ico_self ht))
      exact Real.tendsto_exp_atBot.comp hneg
  simpa using tendsto_const_nhds.sub hzero

private lemma contDiffOn_luceCdfInv_Icc {f : ℝ → ℝ} (hf_cont : ContinuousOn f (Ioo (0 : ℝ) 1))
    (hf_pos : ∀ t ∈ Ico (0 : ℝ) 1, 0 < f t) (hf_anti : AntitoneOn f (Ico (0 : ℝ) 1))
    {γ : ℝ} (hγ : γ ∈ Ioo (0 : ℝ) 1) :
    ContDiffOn ℝ 1 (luceCdfInv f) (Icc (0 : ℝ) γ) := by
  have hF_deriv : ∀ x : ℝ, HasDerivAt (luceCdf f) (luceDenom f x) x :=
    hasDerivAt_luceCdf_all hf_cont hf_pos hf_anti
  have hF_diff : Differentiable ℝ (luceCdf f) := fun x ↦ (hF_deriv x).differentiableAt
  have hF_sm : StrictMono (luceCdf f) :=
    strictMono_of_deriv_pos fun x ↦
      (hF_deriv x).deriv.symm ▸ luceDenom_pos_all hf_cont hf_pos hf_anti x
  have hF_tend : Tendsto (luceCdf f) atTop (𝓝 1) := tendsto_luceCdf_atTop_of_cont hf_cont hf_pos
  have hF_lt1 : ∀ x : ℝ, 0 ≤ x → luceCdf f x < 1 := fun x hx ↦ by
    rw [luceCdf_eq_Ioo, sub_lt_self_iff,
      setIntegral_pos_iff_support_of_nonneg_ae (Eventually.of_forall fun _ ↦ (Real.exp_pos _).le)
        (integrableOn_exp_all hf_cont hf_pos hf_anti x)]
    rw [show Function.support (fun t ↦ Real.exp (-x * f t)) = univ by
        ext t; simp [(Real.exp_pos _).ne'], univ_inter, Real.volume_Ioo]
    norm_num
  let a : ℝ := luceCdf f (-1)
  have ha_neg : a < 0 := by
    have h := hF_sm (show (-1 : ℝ) < 0 by norm_num); rwa [luceCdf_zero] at h
  let g : ℝ → ℝ := fun y ↦ sInf {x : ℝ | -1 ≤ x ∧ y ≤ luceCdf f x}
  have hg_left : ∀ x : ℝ, -1 ≤ x → g (luceCdf f x) = x := fun x hx ↦ by
    dsimp only [g]
    rw [show {z : ℝ | -1 ≤ z ∧ luceCdf f x ≤ luceCdf f z} = Ici x by
      ext z; simp only [mem_ofPred_eq, mem_Ici]
      exact ⟨fun ⟨_, hle⟩ ↦ hF_sm.le_iff_le.mp hle, fun hxz ↦ ⟨hx.trans hxz, hF_sm.monotone hxz⟩⟩,
      csInf_Ici]
  have hex : ∀ y ∈ Ioo a 1, ∃ x : ℝ, -1 < x ∧ luceCdf f x = y := fun y hy ↦ by
    obtain ⟨M₀, hM₀⟩ := eventually_atTop.mp (hF_tend.eventually (Ioi_mem_nhds hy.2))
    let M := max M₀ 0
    have hMy : y < luceCdf f M := hM₀ M (le_max_left _ _)
    obtain ⟨x, hx, hfx⟩ := intermediate_value_Icc
      (show (-1 : ℝ) ≤ M by linarith [le_max_right M₀ 0])
      hF_diff.continuous.continuousOn ⟨hy.1.le, hMy.le⟩
    refine ⟨x, lt_of_le_of_ne hx.1 fun heq ↦ ?_, hfx⟩
    rw [← heq] at hfx; linarith [hy.1]
  have hg_right : ∀ y ∈ Ioo a 1, luceCdf f (g y) = y := fun y hy ↦ by
    obtain ⟨x, hx, rfl⟩ := hex y hy; rw [hg_left x hx.le]
  have hg_gt : ∀ y ∈ Ioo a 1, -1 < g y := fun y hy ↦ by
    obtain ⟨x, hx, rfl⟩ := hex y hy; rwa [hg_left x hx.le]
  have hg_sm : StrictMonoOn g (Ioo a 1) := fun y₁ hy₁ y₂ hy₂ hlt ↦ by
    by_contra hle; push Not at hle
    have := hF_sm.monotone hle; rw [hg_right y₁ hy₁, hg_right y₂ hy₂] at this; linarith
  have hg_contAt : ∀ y ∈ Ioo a 1, ContinuousAt g y := fun y hy ↦ by
    rw [Metric.continuousAt_iff]
    intro ε hε
    let x := g y
    have hx : -1 < x := hg_gt y hy
    let l := max (x - ε / 2) (-1)
    let r := x + ε / 2
    have hFl : luceCdf f l < y := by
      rw [← hg_right y hy]; exact hF_sm (max_lt (by linarith) hx)
    have hFr : y < luceCdf f r := by
      rw [← hg_right y hy]; exact hF_sm (lt_add_of_pos_right x (half_pos hε))
    have hFl_ge : a ≤ luceCdf f l := hF_sm.monotone (le_max_right _ _)
    have hFr_lt : luceCdf f r < 1 := by
      rcases le_or_gt 0 r with hr0 | hr0
      · exact hF_lt1 r hr0
      · exact (hF_sm hr0).trans (by rw [luceCdf_zero]; exact zero_lt_one)
    refine ⟨min (y - luceCdf f l) (luceCdf f r - y),
      lt_min (sub_pos.mpr hFl) (sub_pos.mpr hFr), fun y' hy' ↦ ?_⟩
    rw [Real.dist_eq] at hy' ⊢
    have h1 := (abs_lt.mp hy').1; have h2 := (abs_lt.mp hy').2
    have hm1 := min_le_left (y - luceCdf f l) (luceCdf f r - y)
    have hm2 := min_le_right (y - luceCdf f l) (luceCdf f r - y)
    have hy'l : luceCdf f l < y' := by linarith
    have hy'r : y' < luceCdf f r := by linarith
    have hy'mem : y' ∈ Ioo a 1 := ⟨lt_of_le_of_lt hFl_ge hy'l, hy'r.trans hFr_lt⟩
    have hlt1 : l < g y' := by
      have : l < g y' ↔ luceCdf f l < luceCdf f (g y') := hF_sm.lt_iff_lt.symm
      rwa [this, hg_right y' hy'mem]
    have hlt2 : g y' < r := by
      have : g y' < r ↔ luceCdf f (g y') < luceCdf f r := hF_sm.lt_iff_lt.symm
      rwa [this, hg_right y' hy'mem]
    have hl_ge : x - ε / 2 ≤ l := le_max_left _ _
    rw [abs_lt]; constructor <;> [linarith; (dsimp only [r] at hlt2; linarith)]
  have hg_deriv : ∀ y ∈ Ioo a 1, HasDerivAt g (luceDenom f (g y))⁻¹ y := fun y hy ↦
    HasDerivAt.of_local_left_inverse (hg_contAt y hy) (hF_deriv (g y))
      (luceDenom_pos_all hf_cont hf_pos hf_anti (g y)).ne'
      (by filter_upwards [isOpen_Ioo.mem_nhds hy] with y' hy'; exact hg_right y' hy')
  have hg_c1 : ContDiffOn ℝ 1 g (Ioo a 1) := by
    rw [show (1 : WithTop ℕ∞) = (0 : ℕ) + 1 by rfl,
      contDiffOn_succ_iff_derivWithin isOpen_Ioo.uniqueDiffOn]
    refine ⟨fun y hy ↦ (hg_deriv y hy).differentiableAt.differentiableWithinAt,
      by simp, ?_⟩
    rw [Nat.cast_zero, contDiffOn_zero]
    have hcont_inv : ContinuousOn (fun y ↦ (luceDenom f (g y))⁻¹) (Ioo a 1) :=
      ((contDiff_one_luceDenom hf_cont hf_pos hf_anti).continuous.comp_continuousOn
        fun y hy ↦ (hg_contAt y hy).continuousWithinAt).inv₀
        fun y hy ↦ (luceDenom_pos_all hf_cont hf_pos hf_anti (g y)).ne'
    refine hcont_inv.congr fun y hy ↦ ?_
    exact (hg_deriv y hy).hasDerivWithinAt.derivWithin (isOpen_Ioo.uniqueDiffWithinAt hy)
  have hsub : Icc (0 : ℝ) γ ⊆ Ioo a 1 := fun y hy ↦
    ⟨lt_of_lt_of_le ha_neg hy.1, lt_of_le_of_lt hy.2 hγ.2⟩
  refine (hg_c1.mono hsub).congr fun y hy ↦ ?_
  rw [luceCdfInv_def]
  dsimp only [g]
  congr 1
  ext x
  simp only [mem_ofPred_eq]
  refine ⟨fun ⟨hx0, hle⟩ ↦ ⟨by linarith, hle⟩, fun ⟨_, hle⟩ ↦ ⟨?_, hle⟩⟩
  have h0le : luceCdf f 0 ≤ luceCdf f x := by rw [luceCdf_zero]; exact hy.1.trans hle
  exact hF_sm.le_iff_le.mp h0le

/-- **Regularity and strict positivity of the Luce permuton density on `[0, γ]²`** (used to apply
Proposition 3.12 in Step 3 of Theorem 3.13): if $f \in C^1([0, 1))$ is positive and non-increasing,
then for every $\gamma \in (0, 1)$, $\rho_f$ is $C^1$ and strictly bounded away from $0$ on
$[0, \gamma] \times [0, \gamma]$. -/
theorem luceDensity_contDiffOn_and_pos {f : ℝ → ℝ}
    (hf_c1 : ContDiffOn ℝ 1 f (Ico (0 : ℝ) 1))
    (hf_pos : ∀ t ∈ Ico (0 : ℝ) 1, 0 < f t)
    (hf_anti : AntitoneOn f (Ico (0 : ℝ) 1))
    {γ : ℝ} (hγ : γ ∈ Ioo (0 : ℝ) 1) :
    ContDiffOn ℝ 1 (luceDensity f) (Icc 0 γ ×ˢ Icc 0 γ) ∧
      ∃ c > 0, ∀ p ∈ Icc 0 γ ×ˢ Icc 0 γ, c ≤ luceDensity f p := by
  have hf_cont : ContinuousOn f (Ioo (0 : ℝ) 1) := hf_c1.continuousOn.mono Ioo_subset_Ico_self
  let K : Set (ℝ × ℝ) := Icc (0 : ℝ) γ ×ˢ Icc (0 : ℝ) γ
  have h1 : ContDiffOn ℝ 1 (fun p : ℝ × ℝ ↦ f p.1) K :=
    (hf_c1.mono (Icc_subset_Ico_right hγ.2)).comp contDiff_fst.contDiffOn fun _ hp ↦ hp.1
  have h2 : ContDiffOn ℝ 1 (fun p : ℝ × ℝ ↦ luceCdfInv f p.2) K :=
    (contDiffOn_luceCdfInv_Icc hf_cont hf_pos hf_anti hγ).comp
      contDiff_snd.contDiffOn fun _ hp ↦ hp.2
  have hnum : ContDiffOn ℝ 1 (fun p : ℝ × ℝ ↦ f p.1 * Real.exp (-f p.1 * luceCdfInv f p.2)) K :=
    h1.mul ((h1.neg.mul h2).exp)
  have hden : ContDiffOn ℝ 1 (fun p : ℝ × ℝ ↦ luceDenom f (luceCdfInv f p.2)) K :=
    (contDiff_one_luceDenom hf_cont hf_pos hf_anti).comp_contDiffOn h2
  have hρ_c1 : ContDiffOn ℝ 1 (luceDensity f) K := by
    have hdiv := hnum.div hden fun p _ ↦ (luceDenom_pos_all hf_cont hf_pos hf_anti _).ne'
    exact hdiv.congr fun p _ ↦ luceDensity_eq_div_luceDenom f p
  refine ⟨hρ_c1, ?_⟩
  have hK_comp : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have hK_ne : K.Nonempty := ⟨(0, 0), ⟨left_mem_Icc.mpr hγ.1.le, left_mem_Icc.mpr hγ.1.le⟩⟩
  obtain ⟨p₀, hp₀, hmin⟩ := hK_comp.exists_isMinOn hK_ne hρ_c1.continuousOn
  refine ⟨luceDensity f p₀, ?_, fun p hp ↦ hmin hp⟩
  rw [luceDensity_eq_div_luceDenom]
  exact div_pos (mul_pos (hf_pos p₀.1 ⟨hp₀.1.1, hp₀.1.2.trans_lt hγ.2⟩) (Real.exp_pos _))
    (luceDenom_pos_all hf_cont hf_pos hf_anti _)

/-! ### Section 2: Tail Index Set and Vanishing of the Tail Level-Set Sum -/

/-- The tail index set $\{i \in \mathrm{Fin}\, n : \lfloor (1 - \varepsilon) n \rfloor \le i\}$
corresponding to $[n_\varepsilon, n]$ in Step 1 of Theorem 3.13. -/
noncomputable def tailSet (n : ℕ) (ε : ℝ) : Finset (Fin n) :=
  Finset.univ.filter (fun i : Fin n ↦ ⌊(1 - ε) * (n : ℝ)⌋₊ ≤ i.val)

lemma mem_tailSet_iff {n : ℕ} {ε : ℝ} {i : Fin n} :
    i ∈ tailSet n ε ↔ ⌊(1 - ε) * (n : ℝ)⌋₊ ≤ i.val := by
  simp [tailSet]

/-- The tail level-set sum $\sum_{k \ge k_\varepsilon} \sqrt{\mathrm{Leb}(A_k \cap [1 -
\varepsilon, 1))}$ with $k_\varepsilon = \lfloor -\log f(1 - \varepsilon) \rfloor$ from Step 1 of
Theorem 3.13. -/
noncomputable def tailSqrtSum (f : ℝ → ℝ) (ε : ℝ) : ℝ :=
  ∑' k : ℕ, if ⌊-Real.log (f (1 - ε))⌋₊ ≤ k then
    Real.sqrt (volume.real (levelSet f k ∩ Ico (1 - ε) 1)) else 0

lemma tailSqrtSum_def (f : ℝ → ℝ) (ε : ℝ) :
    tailSqrtSum f ε =
      ∑' k : ℕ, if ⌊-Real.log (f (1 - ε))⌋₊ ≤ k then
        Real.sqrt (volume.real (levelSet f k ∩ Ico (1 - ε) 1)) else 0 := by rfl

theorem tailSqrtSum_nonneg (f : ℝ → ℝ) (ε : ℝ) : 0 ≤ tailSqrtSum f ε :=
  tsum_nonneg fun _ ↦ by split_ifs <;> positivity

private lemma neg_log_monoOn {f : ℝ → ℝ} (hf_pos : ∀ t ∈ Ico (0 : ℝ) 1, 0 < f t)
    (hf_anti : AntitoneOn f (Ico (0 : ℝ) 1)) :
    MonotoneOn (fun t ↦ -Real.log (f t)) (Ico (0 : ℝ) 1) :=
  fun _ hx _ hy hxy ↦ neg_le_neg (Real.log_le_log (hf_pos _ hy) (hf_anti hx hy hxy))

private lemma neg_log_nonneg_of_f0 {f : ℝ → ℝ} (hf_pos : ∀ t ∈ Ico (0 : ℝ) 1, 0 < f t)
    (hf_anti : AntitoneOn f (Ico (0 : ℝ) 1)) (hf0 : f 0 = 1) {t : ℝ} (ht : t ∈ Ico (0 : ℝ) 1) :
    0 ≤ -Real.log (f t) := by
  linarith [Real.log_nonpos (hf_pos t ht).le (hf0 ▸ hf_anti (left_mem_Ico.mpr zero_lt_one) ht ht.1)]

private lemma volume_levelSet_ne_top' (f : ℝ → ℝ) (k : ℕ) : volume (levelSet f k) ≠ ⊤ :=
  ne_top_of_le_ne_top (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)
    (measure_mono fun _ hx ↦ (mem_levelSet_iff.mp hx).1)

private lemma summable_tailSqrtTerm {f : ℝ → ℝ}
    (hsumm : Summable (fun k : ℕ ↦ Real.sqrt (levelMeasure f k))) (N : ℕ) (a : ℝ) :
    Summable (fun k : ℕ ↦
      if N ≤ k then Real.sqrt (volume.real (levelSet f k ∩ Ico a 1)) else 0) := by
  refine Summable.of_nonneg_of_le (fun _ ↦ by split_ifs <;> positivity) (fun k ↦ ?_) hsumm
  split_ifs
  · exact Real.sqrt_le_sqrt ((levelMeasure_def f k).symm ▸
      measureReal_mono inter_subset_left (volume_levelSet_ne_top' f k))
  · exact Real.sqrt_nonneg _

private lemma tendsto_tsum_tail_zero {g : ℕ → ℝ} (hg : Summable g) :
    Tendsto (fun N : ℕ ↦ ∑' k : ℕ, if N ≤ k then g k else 0) atTop (𝓝 0) := by
  have hsplit : ∀ N : ℕ, (∑' k : ℕ, if N ≤ k then g k else 0) =
      (∑' k : ℕ, g k) - ∑ k ∈ Finset.range N, g k := fun N ↦ by
    have h1 : Summable (fun k : ℕ ↦ if k < N then g k else 0) :=
      summable_of_ne_finset_zero (s := Finset.range N) fun k hk ↦ by
        simp [show ¬k < N from fun h ↦ hk (Finset.mem_range.mpr h)]
    have h2 : Summable (fun k : ℕ ↦ if N ≤ k then g k else 0) :=
      (hg.indicator {k | N ≤ k}).congr fun k ↦ by simp [Set.indicator]
    have hpt : ∀ k, g k = (if k < N then g k else 0) + (if N ≤ k then g k else 0) := fun k ↦ by
      by_cases hk : k < N <;>
        simp [hk, show ¬k < N → N ≤ k by omega, show k < N → ¬N ≤ k by omega]
    have hsum := (tsum_congr hpt).trans (h1.tsum_add h2)
    have hfin : (∑' k : ℕ, if k < N then g k else 0) = ∑ k ∈ Finset.range N, g k := by
      rw [tsum_eq_sum (s := Finset.range N)]
      · exact Finset.sum_congr rfl fun k hk ↦ by simp [Finset.mem_range.mp hk]
      · intro k hk; simp [show ¬k < N from fun h ↦ hk (Finset.mem_range.mpr h)]
    linarith
  simp_rw [hsplit]
  simpa using (tendsto_const_nhds (x := ∑' k : ℕ, g k)).sub hg.hasSum.tendsto_sum_nat

/-- **Step 1 of Theorem 3.13 (vanishing of the tail sum)**: under $\sum_k \sqrt{p_k} < \infty$,
$\sum_{k \ge k_\varepsilon} \sqrt{\mathrm{Leb}(A_k \cap [1 - \varepsilon, 1))} \to 0$ as
$\varepsilon \to 0^+$ (covering both Case (a) $\inf_{[0, 1)} f > 0$ and Case (b)
$\inf_{[0, 1)} f = 0$). -/
theorem tail_levelMeasure_sum_tendsto_zero {f : ℝ → ℝ}
    (hf_pos : ∀ t ∈ Ico (0 : ℝ) 1, 0 < f t)
    (hf_anti : AntitoneOn f (Ico (0 : ℝ) 1)) (hf0 : f 0 = 1)
    (hsumm : Summable (fun k : ℕ ↦ Real.sqrt (levelMeasure f k))) :
    Tendsto (tailSqrtSum f) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro δ hδ
  have hmono := neg_log_monoOn hf_pos hf_anti
  by_cases hbdd : ∃ m : ℝ, 0 < m ∧ ∀ t ∈ Ico (0 : ℝ) 1, m ≤ f t
  · obtain ⟨m, hm_pos, hm_le⟩ := hbdd
    let M : ℕ := ⌊-Real.log m⌋₊
    let S : Set ℕ := {k : ℕ | ∃ t ∈ Ico (0 : ℝ) 1, ⌊-Real.log (f t)⌋₊ = k}
    have hS_ne : S.Nonempty := ⟨0, 0, left_mem_Ico.mpr zero_lt_one, by simp [hf0]⟩
    have hS_fin : S.Finite := (Set.finite_Iic M).subset fun k ⟨t, ht, htk⟩ ↦ by
      rw [mem_Iic, ← htk]
      exact Nat.floor_mono (neg_le_neg (Real.log_le_log hm_pos (hm_le t ht)))
    let K : ℕ := hS_fin.toFinset.max' (hS_fin.toFinset_nonempty.mpr hS_ne)
    have hK_mem : K ∈ S := hS_fin.mem_toFinset.mp (Finset.max'_mem _ _)
    obtain ⟨t₀, ht₀, ht₀K⟩ := hK_mem
    have hK_max : ∀ t ∈ Ico (0 : ℝ) 1, ⌊-Real.log (f t)⌋₊ ≤ K := fun t ht ↦
      Finset.le_max' _ _ (hS_fin.mem_toFinset.mpr ⟨t, ht, rfl⟩)
    let η : ℝ := min (1 - t₀) ((δ / 2) ^ 2)
    have hη_pos : 0 < η := lt_min (sub_pos.mpr ht₀.2) (pow_pos (half_pos hδ) 2)
    filter_upwards [Ioo_mem_nhdsGT hη_pos] with ε hε
    have hε_lt1 : ε < 1 - t₀ := hε.2.trans_le (min_le_left _ _)
    have hε_lt2 : ε < (δ / 2) ^ 2 := hε.2.trans_le (min_le_right _ _)
    have h1e_mem : 1 - ε ∈ Ico (0 : ℝ) 1 := ⟨by linarith [ht₀.1], by linarith [hε.1]⟩
    have hke_eq : ⌊-Real.log (f (1 - ε))⌋₊ = K := le_antisymm (hK_max _ h1e_mem)
      (ht₀K ▸ Nat.floor_mono (hmono ht₀ h1e_mem (by linarith)))
    have hgt_empty : ∀ k : ℕ, K < k → levelSet f k = ∅ := fun k hk ↦ by
      rw [eq_empty_iff_forall_notMem]
      intro x hx
      have hx' := mem_levelSet_iff.mp hx
      have hfl : ⌊-Real.log (f x)⌋₊ = k :=
        (Nat.floor_eq_iff (neg_log_nonneg_of_f0 hf_pos hf_anti hf0 (Ioo_subset_Ico_self hx'.1))).mpr
          hx'.2
      have := hK_max x (Ioo_subset_Ico_self hx'.1)
      omega
    have hsum_eq : tailSqrtSum f ε = Real.sqrt (volume.real (levelSet f K ∩ Ico (1 - ε) 1)) := by
      rw [tailSqrtSum_def, hke_eq, tsum_eq_single K]
      · simp
      · intro k hk
        split_ifs with hKk
        · rw [hgt_empty k (lt_of_le_of_ne hKk (Ne.symm hk)), empty_inter, measureReal_empty,
            Real.sqrt_zero]
        · rfl
    have hvol_le : volume.real (levelSet f K ∩ Ico (1 - ε) 1) ≤ ε := by
      calc
        volume.real (levelSet f K ∩ Ico (1 - ε) 1) ≤ volume.real (Ico (1 - ε) 1) :=
          measureReal_mono inter_subset_right measure_Ico_lt_top.ne
        _ = ε := by rw [Real.volume_real_Ico, sub_sub_cancel, max_eq_left hε.1.le]
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (tailSqrtSum_nonneg f ε), hsum_eq]
    calc
      Real.sqrt (volume.real (levelSet f K ∩ Ico (1 - ε) 1)) ≤ Real.sqrt ε :=
        Real.sqrt_le_sqrt hvol_le
      _ ≤ Real.sqrt ((δ / 2) ^ 2) := Real.sqrt_le_sqrt hε_lt2.le
      _ = δ / 2 := Real.sqrt_sq (half_pos hδ).le
      _ < δ := half_lt_self hδ
  · push Not at hbdd
    obtain ⟨N, hN⟩ := eventually_atTop.mp
      ((tendsto_order.mp (tendsto_tsum_tail_zero hsumm)).2 (δ / 2) (half_pos hδ))
    obtain ⟨t₀, ht₀, hft₀⟩ := hbdd (Real.exp (-(N : ℝ))) (Real.exp_pos _)
    have hN_le : N ≤ ⌊-Real.log (f t₀)⌋₊ := by
      have hlog : Real.log (f t₀) < -(N : ℝ) := by
        simpa using Real.log_lt_log (hf_pos t₀ ht₀) hft₀
      exact Nat.le_floor (by linarith)
    have hη_pos : 0 < 1 - t₀ := sub_pos.mpr ht₀.2
    filter_upwards [Ioo_mem_nhdsGT hη_pos] with ε hε
    have h1e_mem : 1 - ε ∈ Ico (0 : ℝ) 1 := ⟨by linarith [ht₀.1, hε.2], by linarith [hε.1]⟩
    have hN_le_ke : N ≤ ⌊-Real.log (f (1 - ε))⌋₊ :=
      hN_le.trans (Nat.floor_mono (hmono ht₀ h1e_mem (by linarith [hε.2])))
    have hle : tailSqrtSum f ε ≤
        ∑' k : ℕ, if N ≤ k then Real.sqrt (levelMeasure f k) else 0 := by
      rw [tailSqrtSum_def]
      refine (summable_tailSqrtTerm hsumm _ _).tsum_le_tsum (fun k ↦ ?_)
        ((hsumm.indicator {k | N ≤ k}).congr fun k ↦ by simp [Set.indicator])
      split_ifs with h1 h2
      · exact Real.sqrt_le_sqrt ((levelMeasure_def f k).symm ▸
          measureReal_mono inter_subset_left (volume_levelSet_ne_top' f k))
      · exact absurd (hN_le_ke.trans h1) h2
      · exact Real.sqrt_nonneg _
      · exact le_rfl
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (tailSqrtSum_nonneg f ε)]
    exact (hle.trans_lt (hN N le_rfl)).trans (half_lt_self hδ)

/-! ### Section 3: Discrete and Continuous Tail LIS Expectation Bounds -/

private lemma integral_restrictedLIS_luceMeasure {n : ℕ} {θ : Fin n → ℝ} (hθ_pos : ∀ i, 0 < θ i)
    (S : Finset (Fin n)) :
    (let _ : MeasurableSpace (Equiv.Perm (Fin n)) := ⊤
      ∫ σ, (restrictedLIS σ S : ℝ) ∂luceMeasure θ) =
      luceExpectedLIS (restrictTuple θ S) := by
  let _ : MeasurableSpace (Equiv.Perm (Fin n)) := ⊤
  let _ : MeasurableSpace (Equiv.Perm (Fin S.card)) := ⊤
  have hlaw := map_subPerm_luceMeasure hθ_pos S
  rw [luceExpectedLIS_def]
  have hfun : (fun k : Fin S.card ↦ θ (S.orderEmbOfFin rfl k)) = restrictTuple θ S :=
    funext fun k ↦ (restrictTuple_apply θ S k).symm
  rw [hfun] at hlaw
  rw [← hlaw, integral_map measurable_from_top.aemeasurable
    Measurable.of_discrete.aestronglyMeasurable]
  simp_rw [restrictedLIS_def]

private lemma limsup_le_of_eventually_le_tendsto {u b : ℕ → ℝ} {L : ℝ}
    (hu_nn : ∀ n, 0 ≤ u n) (hle : ∀ᶠ n in atTop, u n ≤ b n) (hb : Tendsto b atTop (𝓝 L)) :
    limsup u atTop ≤ L := by
  have hcob : IsCoboundedUnder (· ≤ ·) atTop u := isCoboundedUnder_le_of_le atTop hu_nn
  have hbdd : IsBoundedUnder (· ≤ ·) atTop b := hb.isBoundedUnder_le
  exact (limsup_le_limsup hle hcob hbdd).trans_eq hb.limsup_eq

/-- **Step 1 of Theorem 3.13 (discrete tail expectation bound)**: under convexity of $-\log f$ and
$\sum_k \sqrt{p_k} < \infty$, for every $\varepsilon \in (0, 1)$,
$$\limsup_{n \to \infty} \frac{1}{\sqrt{n}} \mathbb{E}\bigl[\mathrm{LIS}(\tau_n^{[n_\varepsilon,
n]})\bigr] \le 4 e^{3/2} \sum_{k \ge k_\varepsilon} \sqrt{\mathrm{Leb}(A_k \cap [1 - \varepsilon,
1))}.$$ -/
theorem discrete_tail_lis_expectation_limsup_le {f : ℝ → ℝ}
    (hf_pos : ∀ t ∈ Ico (0 : ℝ) 1, 0 < f t)
    (hf_anti : AntitoneOn f (Ico (0 : ℝ) 1)) (hf0 : f 0 = 1)
    (hconv : ConvexOn ℝ (Ico (0 : ℝ) 1) (fun t ↦ -Real.log (f t)))
    (hsumm : Summable (fun k : ℕ ↦ Real.sqrt (levelMeasure f k)))
    {ε : ℝ} (hε : ε ∈ Ioo (0 : ℝ) 1) :
    limsup (fun n : ℕ ↦
        (let _ : MeasurableSpace (Equiv.Perm (Fin n)) := ⊤
          ∫ σ, (restrictedLIS σ (tailSet n ε) : ℝ) ∂luceMeasure (canonicalWeights f n)) /
        Real.sqrt (n : ℝ)) atTop ≤
      4 * Real.exp (3 / 2 : ℝ) * tailSqrtSum f ε := by
  have hp_anti := convex_neg_log_imp_antitone_levelMeasure hf_pos hf_anti hf0 hconv
  refine limsup_le_of_eventually_le_tendsto
    (b := fun n : ℕ ↦
      6 * Real.exp (3 / 2 : ℝ) / Real.sqrt (n : ℝ) +
        4 * Real.exp (3 / 2 : ℝ) * tailSqrtSum f ε)
    (fun n ↦ div_nonneg (by
      let _ : MeasurableSpace (Equiv.Perm (Fin n)) := ⊤
      exact integral_nonneg fun _ ↦ Nat.cast_nonneg _) (Real.sqrt_nonneg _))
    ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have hsq_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
    have hθ_pos : ∀ i : Fin n, 0 < canonicalWeights f n i := fun i ↦ by
      rw [canonicalWeights_apply]
      exact hf_pos _ ⟨div_nonneg (Nat.cast_nonneg _) hn_pos.le,
        (div_lt_one hn_pos).mpr (by exact_mod_cast i.isLt)⟩
    rw [integral_restrictedLIS_luceMeasure hθ_pos (tailSet n ε)]
    have h1 := luceExpectedLIS_le_two_exp_three_halves_mul_growthSum
      (θ := restrictTuple (canonicalWeights f n) (tailSet n ε))
      fun j ↦ by rw [restrictTuple_apply]; exact hθ_pos _
    have h2 : growthSum (restrictTuple (canonicalWeights f n) (tailSet n ε)) ≤
        3 + 2 * ∑' k : ℕ, if ⌊-Real.log (f (1 - ε))⌋₊ ≤ k then
          Real.sqrt ((n : ℝ) * volume.real (levelSet f k ∩ Ico (1 - ε) 1)) else 0 := by
      simpa only [tailSet] using
        growthSum_canonicalWeights_tail_le hf_pos hf_anti hf0 hp_anti hsumm hε hn
    have htsum_eq : (∑' k : ℕ, if ⌊-Real.log (f (1 - ε))⌋₊ ≤ k then
          Real.sqrt ((n : ℝ) * volume.real (levelSet f k ∩ Ico (1 - ε) 1)) else 0) =
        Real.sqrt (n : ℝ) * tailSqrtSum f ε := by
      rw [tailSqrtSum_def, ← tsum_mul_left]
      refine tsum_congr fun k ↦ ?_
      split_ifs
      · rw [Real.sqrt_mul hn_pos.le]
      · rw [mul_zero]
    rw [htsum_eq] at h2
    have h3 : luceExpectedLIS (restrictTuple (canonicalWeights f n) (tailSet n ε)) ≤
        6 * Real.exp (3 / 2 : ℝ) +
          4 * Real.exp (3 / 2 : ℝ) * Real.sqrt (n : ℝ) * tailSqrtSum f ε := by
      have hmul := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ 2 * Real.exp (3 / 2 : ℝ))
      linarith
    rw [div_le_iff₀ hsq_pos]
    calc
      luceExpectedLIS (restrictTuple (canonicalWeights f n) (tailSet n ε))
        ≤ 6 * Real.exp (3 / 2 : ℝ) +
            4 * Real.exp (3 / 2 : ℝ) * Real.sqrt (n : ℝ) * tailSqrtSum f ε := h3
      _ = (6 * Real.exp (3 / 2 : ℝ) / Real.sqrt (n : ℝ) +
            4 * Real.exp (3 / 2 : ℝ) * tailSqrtSum f ε) * Real.sqrt (n : ℝ) := by
          field_simp [hsq_pos.ne']
  · have hsqrt_top : Tendsto (fun n : ℕ ↦ Real.sqrt (n : ℝ)) atTop atTop :=
      Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
    have hdiv0 : Tendsto (fun n : ℕ ↦ 6 * Real.exp (3 / 2 : ℝ) / Real.sqrt (n : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hsqrt_top
    simpa using hdiv0.add tendsto_const_nhds

private lemma measurable_sorted_apply {n : ℕ} (i : Fin n) :
    Measurable (fun u : Fin n → ℝ ↦ u (Tuple.sort u i)) := by
  let _ : MeasurableSpace (Equiv.Perm (Fin n)) := ⊤
  have hts : Measurable (Tuple.sort : (Fin n → ℝ) → Equiv.Perm (Fin n)) := by
    rw [show (Tuple.sort : (Fin n → ℝ) → Equiv.Perm (Fin n)) =
        (fun τ : Equiv.Perm (Fin n) ↦ τ⁻¹) ∘ inducedPerm from funext fun u ↦ by simp]
    exact measurable_from_top.comp measurable_inducedPerm
  rw [show (fun u : Fin n → ℝ ↦ u (Tuple.sort u i)) = fun u ↦ ∑ τ : Equiv.Perm (Fin n),
      (Tuple.sort ⁻¹' {τ}).indicator (fun u ↦ u (τ i)) u from funext fun u ↦ by
    rw [Finset.sum_eq_single (Tuple.sort u)]
    · simp
    · intro τ _ hne; exact Set.indicator_of_notMem (by simp [hne.symm]) _
    · intro h; exact absurd (Finset.mem_univ _) h]
  exact Finset.measurable_sum _ fun τ _ ↦
    (measurable_pi_apply (τ i)).indicator (hts trivial)

private lemma integrable_restrictedLIS_sorted {f : ℝ → ℝ} (hf_meas : Measurable f)
    (hf_pos : ∀ t ∈ Ico (0 : ℝ) 1, 0 < f t) {n : ℕ} (S : Finset (Fin n)) :
    Integrable (fun u : Fin n → ℝ ↦
        let _ : MeasurableSpace (Equiv.Perm (Fin n)) := ⊤
        ∫ σ, (restrictedLIS σ S : ℝ) ∂luceMeasure (fun i ↦ f (u (Tuple.sort u i))))
      (Measure.pi fun _ : Fin n ↦ unitUniformMeasure) := by
  let μU : Measure (Fin n → ℝ) := Measure.pi fun _ : Fin n ↦ unitUniformMeasure
  have hae : ∀ᵐ u ∂μU, ∀ i, u i ∈ Ioo (0 : ℝ) 1 :=
    ae_all_iff.mpr fun i ↦
      (measurePreserving_eval (fun _ : Fin n ↦ unitUniformMeasure) i).quasiMeasurePreserving.ae
        ae_mem_Ioo_unitUniformMeasure
  have hwt : ∀ σ : Equiv.Perm (Fin n),
      Measurable (fun u : Fin n → ℝ ↦ luceWeight (fun i ↦ f (u (Tuple.sort u i))) σ) := fun σ ↦ by
    simp only [luceWeight_def]
    exact Finset.measurable_prod _ fun k _ ↦
      (hf_meas.comp (measurable_sorted_apply (σ⁻¹ k))).div
        (Finset.measurable_sum _ fun j _ ↦ hf_meas.comp (measurable_sorted_apply (σ⁻¹ j)))
  have hmeas_sum : Measurable (fun u : Fin n → ℝ ↦
      ∑ σ : Equiv.Perm (Fin n),
        luceWeight (fun i ↦ f (u (Tuple.sort u i))) σ * (restrictedLIS σ S : ℝ)) :=
    Finset.measurable_sum _ fun σ _ ↦ (hwt σ).mul measurable_const
  have hae_eq : (fun u : Fin n → ℝ ↦
      ∑ σ : Equiv.Perm (Fin n),
        luceWeight (fun i ↦ f (u (Tuple.sort u i))) σ * (restrictedLIS σ S : ℝ)) =ᵐ[μU]
      fun u ↦ (let _ : MeasurableSpace (Equiv.Perm (Fin n)) := ⊤
        ∫ σ, (restrictedLIS σ S : ℝ) ∂luceMeasure (fun i ↦ f (u (Tuple.sort u i)))) := by
    filter_upwards [hae] with u hu
    exact (integral_luceMeasure (fun i ↦ hf_pos _ ⟨(hu _).1.le, (hu _).2⟩) _).symm
  refine (integrable_const (n : ℝ)).mono' (hmeas_sum.aestronglyMeasurable.congr hae_eq) ?_
  filter_upwards [hae] with u hu
  have hθ : ∀ i, 0 < f (u (Tuple.sort u i)) := fun i ↦ hf_pos _ ⟨(hu _).1.le, (hu _).2⟩
  rw [integral_luceMeasure hθ, Real.norm_eq_abs, abs_of_nonneg
    (Finset.sum_nonneg fun σ _ ↦ mul_nonneg (luceWeight_nonneg hθ σ) (Nat.cast_nonneg _))]
  calc
    ∑ σ : Equiv.Perm (Fin n), luceWeight (fun i ↦ f (u (Tuple.sort u i))) σ *
        (restrictedLIS σ S : ℝ)
      ≤ ∑ σ : Equiv.Perm (Fin n), luceWeight (fun i ↦ f (u (Tuple.sort u i))) σ * (n : ℝ) :=
        Finset.sum_le_sum fun σ _ ↦
          mul_le_mul_of_nonneg_left (by
            rw [restrictedLIS_def]
            exact Nat.cast_le.mpr
              (((subPerm σ S).lis_le_card).trans (S.card_le_univ.trans_eq (Finset.card_fin n))))
            (luceWeight_nonneg hθ σ)
    _ = (n : ℝ) := by rw [← Finset.sum_mul, sum_luceWeight_eq_one hθ, one_mul]

private lemma measurableSet_levelSet_inter {f : ℝ → ℝ} (hf_meas : Measurable f) (k : ℕ) (a : ℝ) :
    MeasurableSet (levelSet f k ∩ Ico a 1) := by
  have hmlog : Measurable (fun x ↦ -Real.log (f x)) := (Real.measurable_log.comp hf_meas).neg
  have hl : MeasurableSet (levelSet f k) := by
    rw [show levelSet f k = Ioo (0 : ℝ) 1 ∩ ((fun x ↦ -Real.log (f x)) ⁻¹' Ici (k : ℝ)) ∩
        ((fun x ↦ -Real.log (f x)) ⁻¹' Iio ((k : ℝ) + 1)) by
      ext x; simp [mem_levelSet_iff, and_assoc]]
    exact (measurableSet_Ioo.inter (hmlog measurableSet_Ici)).inter (hmlog measurableSet_Iio)
  exact hl.inter measurableSet_Ico

private lemma integral_tailCountSum_le {f : ℝ → ℝ} (hf_meas : Measurable f)
    (hsumm : Summable (fun k : ℕ ↦ Real.sqrt (levelMeasure f k)))
    (a : ℝ) (N n : ℕ) :
    let μU : Measure (Fin n → ℝ) := Measure.pi fun _ : Fin n ↦ unitUniformMeasure
    let M : ℕ → (Fin n → ℝ) → ℕ := fun k u ↦
      ∑ r : Fin n, by classical exact if u r ∈ levelSet f k ∩ Ico a 1 then (1 : ℕ) else 0
    let T : (Fin n → ℝ) → ℝ := fun u ↦
      ∑' k : ℕ, if N ≤ k then Real.sqrt (M k u : ℝ) else 0
    Integrable T μU ∧
      ∫ u, T u ∂μU ≤ Real.sqrt (n : ℝ) *
        ∑' k : ℕ, if N ≤ k then Real.sqrt (volume.real (levelSet f k ∩ Ico a 1)) else 0 := by
  classical
  intro μU M T
  have hM_meas : ∀ k, Measurable (fun u ↦ Real.sqrt (M k u : ℝ)) := fun k ↦
    Real.continuous_sqrt.measurable.comp (measurable_from_top.comp (Finset.measurable_sum _
      fun r _ ↦ Measurable.ite
        ((measurableSet_levelSet_inter hf_meas k a).preimage (measurable_pi_apply r))
        measurable_const measurable_const))
  have hM_int : ∀ k, Integrable (fun u ↦ Real.sqrt (M k u : ℝ)) μU := fun k ↦
    (integrable_const (Real.sqrt (n : ℝ))).mono' (hM_meas k).aestronglyMeasurable
      (ae_of_all _ fun u ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
        refine Real.sqrt_le_sqrt (Nat.cast_le.mpr ?_)
        calc
          M k u ≤ ∑ _r : Fin n, (1 : ℕ) := Finset.sum_le_sum fun r _ ↦ by split_ifs <;> omega
          _ = n := by simp)
  have hT_fin : ∀ u : Fin n → ℝ,
      let S_u : Finset ℕ := Finset.univ.image (fun r : Fin n ↦ ⌊-Real.log (f (u r))⌋₊)
      (∀ k ∉ S_u, M k u = 0) ∧ T u ≤ (n : ℝ) ∧
        ENNReal.ofReal (T u) =
          ∑' k : ℕ, ENNReal.ofReal (if N ≤ k then Real.sqrt (M k u : ℝ) else 0) :=
    fun u ↦ by
      intro S_u
      have hzero : ∀ k ∉ S_u, M k u = 0 := fun k hk ↦ by
        dsimp only [M]
        refine Finset.sum_eq_zero fun r _ ↦ ?_
        split_ifs with hr
        · exfalso; apply hk
          have hr' := mem_levelSet_iff.mp hr.1
          have hfl : ⌊-Real.log (f (u r))⌋₊ = k :=
            (Nat.floor_eq_iff (le_trans (Nat.cast_nonneg k) hr'.2.1)).mpr hr'.2
          exact Finset.mem_image.mpr ⟨r, Finset.mem_univ r, hfl⟩
        · rfl
      have hT_sum : T u = ∑ k ∈ S_u, if N ≤ k then Real.sqrt (M k u : ℝ) else 0 :=
        tsum_eq_sum fun k hk ↦ by rw [hzero k hk]; simp
      have hT_enn : (∑' k : ℕ, ENNReal.ofReal (if N ≤ k then Real.sqrt (M k u : ℝ) else 0)) =
          ∑ k ∈ S_u, ENNReal.ofReal (if N ≤ k then Real.sqrt (M k u : ℝ) else 0) :=
        tsum_eq_sum fun k hk ↦ by rw [hzero k hk]; simp
      have hsum_M : ∑ k ∈ S_u, M k u ≤ n := by
        dsimp only [M]
        rw [Finset.sum_comm]
        calc
          ∑ r : Fin n, ∑ k ∈ S_u, (if u r ∈ levelSet f k ∩ Ico a 1 then (1 : ℕ) else 0)
            ≤ ∑ _r : Fin n, (1 : ℕ) := Finset.sum_le_sum fun r _ ↦ by
                let k₀ : ℕ := ⌊-Real.log (f (u r))⌋₊
                have hle1 : ∑ k ∈ S_u, (if u r ∈ levelSet f k ∩ Ico a 1 then (1 : ℕ) else 0) ≤
                    if u r ∈ levelSet f k₀ ∩ Ico a 1 then (1 : ℕ) else 0 := by
                  rw [Finset.sum_eq_single k₀]
                  · intro k _ hk
                    split_ifs with hmem
                    · exfalso; apply hk
                      have h' := mem_levelSet_iff.mp hmem.1
                      exact ((Nat.floor_eq_iff (le_trans (Nat.cast_nonneg k) h'.2.1)).mpr h'.2).symm
                    · rfl
                  · intro hnot
                    exact absurd (Finset.mem_image.mpr ⟨r, Finset.mem_univ r, rfl⟩) hnot
                exact hle1.trans (by split_ifs <;> omega)
          _ = n := by simp
      have hT_le : T u ≤ (n : ℝ) := by
        rw [hT_sum]
        calc
          ∑ k ∈ S_u, (if N ≤ k then Real.sqrt (M k u : ℝ) else 0)
            ≤ ∑ k ∈ S_u, (M k u : ℝ) := Finset.sum_le_sum fun k _ ↦ by
                split_ifs
                · rcases Nat.eq_zero_or_pos (M k u) with h0 | hp
                  · simp [h0]
                  · have h1 : (1 : ℝ) ≤ (M k u : ℝ) := by exact_mod_cast hp
                    exact Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith⟩
                · exact Nat.cast_nonneg _
          _ ≤ (n : ℝ) := by exact_mod_cast hsum_M
      refine ⟨hzero, hT_le, ?_⟩
      rw [hT_sum, hT_enn, ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ by split_ifs <;> positivity]
  have hT_nn : ∀ u, 0 ≤ T u := fun u ↦ tsum_nonneg fun _ ↦ by split_ifs <;> positivity
  have hT_int : Integrable T μU := by
    have hmeas : Measurable (fun u ↦
        (∑' k : ℕ, ENNReal.ofReal (if N ≤ k then Real.sqrt (M k u : ℝ) else 0)).toReal) :=
      (Measurable.tsum fun k ↦ by
        split_ifs
        · exact (hM_meas k).ennreal_ofReal
        · exact measurable_const).ennreal_toReal
    have heq : (fun u ↦
        (∑' k : ℕ, ENNReal.ofReal (if N ≤ k then Real.sqrt (M k u : ℝ) else 0)).toReal) = T :=
      funext fun u ↦ by rw [← (hT_fin u).2.2, ENNReal.toReal_ofReal (hT_nn u)]
    rw [heq] at hmeas
    refine (integrable_const (n : ℝ)).mono' hmeas.aestronglyMeasurable (ae_of_all _ fun u ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (hT_nn u)]
    exact (hT_fin u).2.1
  have hterm_le : ∀ k : ℕ,
      ∫ u, Real.sqrt (M k u : ℝ) ∂μU ≤
        Real.sqrt (n : ℝ) * Real.sqrt (volume.real (levelSet f k ∩ Ico a 1)) := fun k ↦ by
    have hsub : levelSet f k ∩ Ico a 1 ⊆ Icc (0 : ℝ) 1 :=
      fun _ hx ↦ Ioo_subset_Icc_self (mem_levelSet_iff.mp hx.1).1
    have hp1 : volume.real (levelSet f k ∩ Ico a 1) ≤ 1 :=
      (measureReal_mono hsub (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)).trans_eq
        (by rw [Real.volume_real_Icc, sub_zero, max_eq_left zero_le_one])
    let pk : unitInterval := ⟨volume.real (levelSet f k ∩ Ico a 1), measureReal_nonneg, hp1⟩
    have hbi := (integral_sqrt_sum_indicators_asymp (P := μU)
      (X := fun r (u : Fin n → ℝ) ↦ u r) (fun r ↦ measurable_pi_apply r)
      (iIndepFun_pi (fun _ ↦ aemeasurable_id)) (measurableSet_levelSet_inter hf_meas k a) pk
      fun r ↦ by
        have hmp := measurePreserving_eval (fun _ : Fin n ↦ unitUniformMeasure) r
        rw [show {u : Fin n → ℝ | u r ∈ levelSet f k ∩ Ico a 1} =
            Function.eval r ⁻¹' (levelSet f k ∩ Ico a 1) from rfl,
          Measure.real,
          hmp.measure_preimage (measurableSet_levelSet_inter hf_meas k a).nullMeasurableSet,
          unitUniformMeasure_def, Measure.restrict_apply (measurableSet_levelSet_inter hf_meas k a),
          inter_eq_left.mpr hsub]
        rfl).2
    have hbi' : ∫ u, Real.sqrt (M k u : ℝ) ∂μU ≤
        min ((n : ℝ) * (pk : ℝ)) (Real.sqrt ((n : ℝ) * (pk : ℝ))) := by
      convert hbi using 1
      refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
      dsimp only [M]; congr 2; exact Finset.sum_congr rfl fun r _ ↦ by split_ifs <;> rfl
    exact (hbi'.trans (min_le_right _ _)).trans_eq (Real.sqrt_mul (Nat.cast_nonneg n) _)
  have hlint : ∫⁻ u, ENNReal.ofReal (T u) ∂μU =
      ∑' k : ℕ, ENNReal.ofReal (if N ≤ k then ∫ u, Real.sqrt (M k u : ℝ) ∂μU else 0) := by
    calc
      ∫⁻ u, ENNReal.ofReal (T u) ∂μU
        = ∫⁻ u, ∑' k : ℕ, ENNReal.ofReal (if N ≤ k then Real.sqrt (M k u : ℝ) else 0) ∂μU :=
            lintegral_congr fun u ↦ (hT_fin u).2.2
      _ = ∑' k : ℕ, ∫⁻ u, ENNReal.ofReal (if N ≤ k then Real.sqrt (M k u : ℝ) else 0) ∂μU :=
            lintegral_tsum fun k ↦ by
              split_ifs
              · exact (hM_meas k).ennreal_ofReal.aemeasurable
              · exact measurable_const.aemeasurable
      _ = ∑' k : ℕ, ENNReal.ofReal (if N ≤ k then ∫ u, Real.sqrt (M k u : ℝ) ∂μU else 0) :=
            tsum_congr fun k ↦ by
              split_ifs
              · exact (ofReal_integral_eq_lintegral_ofReal (hM_int k)
                  (ae_of_all _ fun _ ↦ Real.sqrt_nonneg _)).symm
              · simp
  have hsum_fin : ∑' k : ℕ,
      ENNReal.ofReal (if N ≤ k then ∫ u, Real.sqrt (M k u : ℝ) ∂μU else 0) ≠ ⊤ := by
    rw [← hlint, ← ofReal_integral_eq_lintegral_ofReal hT_int (ae_of_all _ hT_nn)]
    exact ENNReal.ofReal_ne_top
  have hsumm_int : Summable (fun k : ℕ ↦ if N ≤ k then ∫ u, Real.sqrt (M k u : ℝ) ∂μU else 0) :=
    (ENNReal.summable_toReal hsum_fin).congr fun k ↦
      ENNReal.toReal_ofReal (by
        split_ifs <;> [exact integral_nonneg fun _ ↦ Real.sqrt_nonneg _; rfl])
  have hint_eq : ∫ u, T u ∂μU =
      ∑' k : ℕ, if N ≤ k then ∫ u, Real.sqrt (M k u : ℝ) ∂μU else 0 := by
    have h1 : ENNReal.ofReal (∫ u, T u ∂μU) =
        ENNReal.ofReal (∑' k : ℕ, if N ≤ k then ∫ u, Real.sqrt (M k u : ℝ) ∂μU else 0) := by
      rw [ofReal_integral_eq_lintegral_ofReal hT_int (ae_of_all _ hT_nn), hlint,
        ENNReal.ofReal_tsum_of_nonneg (fun k ↦ by
          split_ifs <;> [exact integral_nonneg fun _ ↦ Real.sqrt_nonneg _; rfl]) hsumm_int]
    exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg hT_nn)
      (tsum_nonneg fun k ↦ by
        split_ifs <;> [exact integral_nonneg fun _ ↦ Real.sqrt_nonneg _; rfl])).mp h1
  refine ⟨hT_int, ?_⟩
  rw [hint_eq, ← tsum_mul_left]
  refine hsumm_int.tsum_le_tsum (fun k ↦ ?_) ((summable_tailSqrtTerm hsumm N a).mul_left _)
  split_ifs
  · exact hterm_le k
  · simp

private lemma tendsto_sqrt_mul_exp_neg_zero {c : ℝ} (hc : 0 < c) :
    Tendsto (fun n : ℕ ↦ Real.sqrt (n : ℝ) * Real.exp (-c * (n : ℝ))) atTop (𝓝 0) := by
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ mul_nonneg (Real.sqrt_nonneg _)
    (Real.exp_pos _).le) ?_ (tendsto_const_nhds.div_atTop
      ((Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop hc) :
      Tendsto (fun n : ℕ ↦ (1 : ℝ) / (c * Real.sqrt (n : ℝ))) atTop (𝓝 0))
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hsq_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
  have hexp : Real.exp (-c * (n : ℝ)) ≤ (c * (n : ℝ))⁻¹ := by
    rw [show -c * (n : ℝ) = -(c * (n : ℝ)) by ring, Real.exp_neg]
    exact inv_anti₀ (mul_pos hc hn_pos) (by linarith [Real.add_one_le_exp (c * (n : ℝ))])
  calc
    Real.sqrt (n : ℝ) * Real.exp (-c * (n : ℝ))
      ≤ Real.sqrt (n : ℝ) * (c * (n : ℝ))⁻¹ :=
        mul_le_mul_of_nonneg_left hexp hsq_pos.le
    _ = 1 / (c * Real.sqrt (n : ℝ)) := by
        rw [one_div, mul_inv, mul_inv, ← mul_assoc, mul_comm (Real.sqrt (n : ℝ)) c⁻¹, mul_assoc]
        congr 1
        rw [mul_inv_eq_iff_eq_mul₀ hn_pos.ne', eq_inv_mul_iff_mul_eq₀ hsq_pos.ne',
          Real.mul_self_sqrt hn_pos.le]

/-- **Step 1 of Theorem 3.13 (continuous tail expectation bound)**: for measurable, positive,
non-increasing $f$ on $[0, 1)$ with $f(0) = 1$ and $\sum_k \sqrt{p_k} < \infty$, for every
$\varepsilon \in (0, 1/2)$,
$$\limsup_{n \to \infty} \frac{1}{\sqrt{n}} \mathbb{E}\bigl[\mathrm{LIS}(\sigma_n^{[n_\varepsilon,
n]})\bigr] \le 2 e^{3/2} \sum_{k \ge k_{2\varepsilon}} \sqrt{\mathrm{Leb}(A_k \cap [1 -
2\varepsilon, 1))}.$$ -/
theorem continuous_tail_lis_expectation_limsup_le {f : ℝ → ℝ} (hf_meas : Measurable f)
    (hf_pos : ∀ t ∈ Ico (0 : ℝ) 1, 0 < f t)
    (hf_anti : AntitoneOn f (Ico (0 : ℝ) 1)) (hf0 : f 0 = 1)
    (hsumm : Summable (fun k : ℕ ↦ Real.sqrt (levelMeasure f k)))
    {ε : ℝ} (hε : ε ∈ Ioo (0 : ℝ) (1 / 2)) :
    limsup (fun n : ℕ ↦
        (let _ : MeasurableSpace (Equiv.Perm (Fin n)) := ⊤
          ∫ σ, (restrictedLIS σ (tailSet n ε) : ℝ)
            ∂(@unitSquareSamplePerm n (lucePermutonMeasure f) ⊤)) /
        Real.sqrt (n : ℝ)) atTop ≤
      2 * Real.exp (3 / 2 : ℝ) * tailSqrtSum f (2 * ε) := by
  classical
  have h2ε_mem : 1 - 2 * ε ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hε.2], by linarith [hε.1]⟩
  have hmono := neg_log_monoOn hf_pos hf_anti
  let k₂ : ℕ := ⌊-Real.log (f (1 - 2 * ε))⌋₊
  refine limsup_le_of_eventually_le_tendsto
    (b := fun n : ℕ ↦
      2 * Real.sqrt (n : ℝ) * Real.exp (-(ε ^ 2 / 2) * (n : ℝ)) +
        2 * Real.exp (3 / 2 : ℝ) * tailSqrtSum f (2 * ε))
    (fun n ↦ div_nonneg (by
      let _ : MeasurableSpace (Equiv.Perm (Fin n)) := ⊤
      exact integral_nonneg fun _ ↦ Nat.cast_nonneg _) (Real.sqrt_nonneg _))
    ?_ ?_
  · obtain ⟨N₀, hN₀⟩ := exists_nat_ge (2 / ε)
    filter_upwards [eventually_ge_atTop (max 1 N₀)] with n hn
    have hn1 : 1 ≤ n := (le_max_left 1 N₀).trans hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
    have hsq_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
    have hinv_le : 1 / (n : ℝ) ≤ ε / 2 := by
      have hge : 2 / ε ≤ (n : ℝ) := hN₀.trans (by exact_mod_cast (le_max_right 1 N₀).trans hn)
      rw [div_le_div_iff₀ hn_pos zero_lt_two]
      have := (div_le_iff₀ hε.1).mp hge; linarith
    let μU : Measure (Fin n → ℝ) := Measure.pi fun _ : Fin n ↦ unitUniformMeasure
    let S : Finset (Fin n) := tailSet n ε
    let B : Set (Fin n → ℝ) :=
      {u | ∃ i : Fin n, ε / 2 < |u (Tuple.sort u i) - (i : ℝ) / (n : ℝ)|}
    have hB_meas : MeasurableSet B := by
      rw [show B = ⋃ i : Fin n, {u : Fin n → ℝ |
          ε / 2 < |u (Tuple.sort u i) - (i : ℝ) / (n : ℝ)|} by ext u; simp [B]]
      exact MeasurableSet.iUnion fun i ↦ measurableSet_lt measurable_const
        (continuous_abs.measurable.comp ((measurable_sorted_apply i).sub measurable_const))
    let M : ℕ → (Fin n → ℝ) → ℕ := fun k u ↦
      ∑ r : Fin n, if u r ∈ levelSet f k ∩ Ico (1 - 2 * ε) 1 then (1 : ℕ) else 0
    let T : (Fin n → ℝ) → ℝ := fun u ↦ ∑' k : ℕ, if k₂ ≤ k then Real.sqrt (M k u : ℝ) else 0
    have hT_nn : ∀ u, 0 ≤ T u := fun u ↦ tsum_nonneg fun _ ↦ by split_ifs <;> positivity
    obtain ⟨hT_int, hT_le⟩ := integral_tailCountSum_le hf_meas hsumm (1 - 2 * ε) k₂ n
    have hae : ∀ᵐ u ∂μU, ∀ i, u i ∈ Ioo (0 : ℝ) 1 :=
      ae_all_iff.mpr fun i ↦
        (measurePreserving_eval (fun _ : Fin n ↦ unitUniformMeasure) i).quasiMeasurePreserving.ae
          ae_mem_Ioo_unitUniformMeasure
    have hpt_ae : ∀ᵐ u ∂μU,
        (let _ : MeasurableSpace (Equiv.Perm (Fin n)) := ⊤
          ∫ σ, (restrictedLIS σ S : ℝ) ∂luceMeasure (fun i ↦ f (u (Tuple.sort u i)))) ≤
          B.indicator (fun _ ↦ (n : ℝ)) u + 2 * Real.exp (3 / 2 : ℝ) * T u := by
      filter_upwards [hae] with u hu
      let θu : Fin n → ℝ := fun i ↦ f (u (Tuple.sort u i))
      have hθ_pos : ∀ i, 0 < θu i := fun i ↦ hf_pos _ ⟨(hu _).1.le, (hu _).2⟩
      by_cases huB : u ∈ B
      · rw [Set.indicator_of_mem huB]
        have hle_n : (let _ : MeasurableSpace (Equiv.Perm (Fin n)) := ⊤
            ∫ σ, (restrictedLIS σ S : ℝ) ∂luceMeasure θu) ≤ (n : ℝ) := by
          rw [integral_luceMeasure hθ_pos]
          calc
            ∑ σ : Equiv.Perm (Fin n), luceWeight θu σ * (restrictedLIS σ S : ℝ)
              ≤ ∑ σ : Equiv.Perm (Fin n), luceWeight θu σ * (n : ℝ) :=
                Finset.sum_le_sum fun σ _ ↦ mul_le_mul_of_nonneg_left (by
                  rw [restrictedLIS_def]
                  exact Nat.cast_le.mpr (((subPerm σ S).lis_le_card).trans
                    (S.card_le_univ.trans_eq (Finset.card_fin n)))) (luceWeight_nonneg hθ_pos σ)
            _ = (n : ℝ) := by rw [← Finset.sum_mul, sum_luceWeight_eq_one hθ_pos, one_mul]
        linarith [mul_nonneg (by positivity : 0 ≤ 2 * Real.exp (3 / 2 : ℝ)) (hT_nn u)]
      · rw [Set.indicator_of_notMem huB, zero_add, integral_restrictedLIS_luceMeasure hθ_pos S]
        have hstep1 := luceExpectedLIS_le_two_exp_three_halves_mul_growthSum
          (θ := restrictTuple θu S) fun j ↦ by rw [restrictTuple_apply]; exact hθ_pos _
        refine hstep1.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
        have hu_ge : ∀ i ∈ S, 1 - 2 * ε ≤ u (Tuple.sort u i) := fun i hi ↦ by
          have hi_ge : ⌊(1 - ε) * (n : ℝ)⌋₊ ≤ i.val := mem_tailSet_iff.mp hi
          have hfloor : (1 - ε) * (n : ℝ) - 1 < (i : ℝ) := by
            have h1 := Nat.lt_floor_add_one ((1 - ε) * (n : ℝ))
            have h2 : (⌊(1 - ε) * (n : ℝ)⌋₊ : ℝ) ≤ (i : ℝ) := by exact_mod_cast hi_ge
            linarith
          have hdiv : 1 - ε - 1 / (n : ℝ) < (i : ℝ) / (n : ℝ) := by
            rw [lt_div_iff₀ hn_pos]; field_simp [hn_pos.ne']; linarith
          have hnot : ¬ (ε / 2 < |u (Tuple.sort u i) - (i : ℝ) / (n : ℝ)|) := fun hlt ↦
            huB ⟨i, hlt⟩
          have habs : |u (Tuple.sort u i) - (i : ℝ) / (n : ℝ)| ≤ ε / 2 := not_lt.mp hnot
          linarith [(abs_le.mp habs).1]
        have hgs_le : growthSum (restrictTuple θu S) ≤ T u := by
          let θS := restrictTuple θu S
          let B_θS : Finset ℤ := Finset.univ.image fun j : Fin S.card ↦ ⌊-Real.log (θS j)⌋
          have hfloor_ge : ∀ j : Fin S.card, (k₂ : ℤ) ≤ ⌊-Real.log (θS j)⌋ := fun j ↦ by
            have hiS : S.orderEmbOfFin rfl j ∈ S := Finset.orderEmbOfFin_mem S rfl j
            have hu_mem : u (Tuple.sort u (S.orderEmbOfFin rfl j)) ∈ Ico (0 : ℝ) 1 :=
              ⟨(hu _).1.le, (hu _).2⟩
            have hlog_ge : -Real.log (f (1 - 2 * ε)) ≤ -Real.log (θS j) := by
              rw [show θS j = f (u (Tuple.sort u (S.orderEmbOfFin rfl j))) from
                restrictTuple_apply θu S j]
              exact hmono (Ioo_subset_Ico_self h2ε_mem) hu_mem (hu_ge _ hiS)
            have hnn := neg_log_nonneg_of_f0 hf_pos hf_anti hf0 (Ioo_subset_Ico_self h2ε_mem)
            have := Int.floor_mono hlog_ge
            rwa [← Int.natCast_floor_eq_floor hnn] at this
          have hact_nn : ∀ z ∈ B_θS, (k₂ : ℤ) ≤ z := fun z hz ↦ by
            rcases Finset.mem_image.mp hz with ⟨j, -, rfl⟩; exact hfloor_ge j
          have hgs_B : growthSum θS = ∑ z ∈ B_θS, Real.sqrt (bucketCard θS z : ℝ) := by
            rw [growthSum_eq_sum_activeBuckets]
            have h1 := Finset.sum_subset (f := fun z ↦ Real.sqrt (bucketCard θS z : ℝ))
              (Finset.subset_union_left (s₁ := activeBuckets θS) (s₂ := B_θS))
              fun z _ hz ↦ by rw [bucketCard_eq_zero_of_notMem_activeBuckets hz]; simp
            have h2 := Finset.sum_subset (f := fun z ↦ Real.sqrt (bucketCard θS z : ℝ))
              (Finset.subset_union_right (s₁ := activeBuckets θS) (s₂ := B_θS))
              fun z _ hz ↦ by
                have hc0 : bucketCard θS z = 0 := by
                  rw [bucketCard_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
                  exact fun j hj ↦ hz (Finset.mem_image.mpr
                    ⟨j, Finset.mem_univ j, mem_weightBucket_iff_floor.mp hj⟩)
                rw [hc0]; simp
            exact h1.trans h2.symm
          let A : Finset ℕ := B_θS.image Int.toNat
          have hgs_A : growthSum θS = ∑ k ∈ A, Real.sqrt (bucketCard θS (k : ℤ) : ℝ) := by
            rw [hgs_B]; symm
            refine Finset.sum_nbij (fun k : ℕ ↦ (k : ℤ))
              (fun k hk ↦ by
                rcases Finset.mem_image.mp hk with ⟨z, hz, rfl⟩
                have hz0 : 0 ≤ z := (Int.natCast_nonneg k₂).trans (hact_nn z hz)
                rwa [Int.toNat_of_nonneg hz0])
              (fun _ _ _ _ h ↦ Int.ofNat.inj h)
              (fun z hz ↦ ⟨z.toNat, Finset.mem_image.mpr ⟨z, hz, rfl⟩,
                Int.toNat_of_nonneg ((Int.natCast_nonneg k₂).trans (hact_nn z hz))⟩)
              (fun _ _ ↦ rfl)
          have hcard_le : ∀ k : ℕ, bucketCard θS (k : ℤ) ≤ M k u := fun k ↦ by
            rw [bucketCard_def]; dsimp only [M]; rw [← Finset.card_filter]
            refine Finset.card_le_card_of_injOn
              (fun j : Fin S.card ↦ Tuple.sort u (S.orderEmbOfFin rfl j)) (fun j hj ↦ ?_)
              (fun a _ b _ h ↦ (S.orderEmbOfFin rfl).injective ((Tuple.sort u).injective h))
            have hiS := Finset.orderEmbOfFin_mem S rfl j
            have hj' := mem_weightBucket_iff.mp hj
            rw [Int.cast_natCast, show θS j = f (u (Tuple.sort u (S.orderEmbOfFin rfl j))) from
              restrictTuple_apply θu S j] at hj'
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              ⟨mem_levelSet_iff.mpr ⟨hu _, hj'⟩, ⟨hu_ge _ hiS, (hu _).2⟩⟩⟩
          have hA_ge : ∀ k ∈ A, k₂ ≤ k := fun k hk ↦ by
            rcases Finset.mem_image.mp hk with ⟨z, hz, rfl⟩
            have hkz := hact_nn z hz; omega
          have hT_summ : Summable (fun k : ℕ ↦ if k₂ ≤ k then Real.sqrt (M k u : ℝ) else 0) :=
            summable_of_ne_finset_zero (s := Finset.univ.image fun r : Fin n ↦
              ⌊-Real.log (f (u r))⌋₊) fun k hk ↦ by
              split_ifs
              · have hM0 : M k u = 0 := by
                  dsimp only [M]; refine Finset.sum_eq_zero fun r _ ↦ ?_
                  split_ifs with hr
                  · exfalso; apply hk
                    have hr' := mem_levelSet_iff.mp hr.1
                    exact Finset.mem_image.mpr ⟨r, Finset.mem_univ r,
                      (Nat.floor_eq_iff (le_trans (Nat.cast_nonneg k) hr'.2.1)).mpr hr'.2⟩
                  · rfl
                simp [hM0]
              · rfl
          rw [hgs_A]
          calc
            ∑ k ∈ A, Real.sqrt (bucketCard θS (k : ℤ) : ℝ)
              ≤ ∑ k ∈ A, if k₂ ≤ k then Real.sqrt (M k u : ℝ) else 0 :=
                Finset.sum_le_sum fun k hk ↦ by
                  rw [ite_eq_left (hA_ge k hk)]
                  exact Real.sqrt_le_sqrt (Nat.cast_le.mpr (hcard_le k))
            _ ≤ T u := hT_summ.sum_le_tsum A fun _ _ ↦ by split_ifs <;> positivity
        exact hgs_le
    rw [integral_unitSquareSamplePerm_lucePermuton hf_meas hf_pos n]
    have hT_le' : ∫ u, T u ∂μU ≤ Real.sqrt (n : ℝ) * tailSqrtSum f (2 * ε) := by
      simpa only [tailSqrtSum_def, k₂, T, M, μU] using hT_le
    have hint_le : ∫ u, (let _ : MeasurableSpace (Equiv.Perm (Fin n)) := ⊤
          ∫ σ, (restrictedLIS σ S : ℝ) ∂luceMeasure (fun i ↦ f (u (Tuple.sort u i)))) ∂μU ≤
        (n : ℝ) * μU.real B +
          2 * Real.exp (3 / 2 : ℝ) * Real.sqrt (n : ℝ) * tailSqrtSum f (2 * ε) := by
      calc
        ∫ u, (let _ : MeasurableSpace (Equiv.Perm (Fin n)) := ⊤
            ∫ σ, (restrictedLIS σ S : ℝ) ∂luceMeasure (fun i ↦ f (u (Tuple.sort u i)))) ∂μU
          ≤ ∫ u, (B.indicator (fun _ ↦ (n : ℝ)) u + 2 * Real.exp (3 / 2 : ℝ) * T u) ∂μU :=
            integral_mono_ae (integrable_restrictedLIS_sorted hf_meas hf_pos S)
              (((integrable_const (n : ℝ)).indicator hB_meas).add (hT_int.const_mul _)) hpt_ae
        _ = (∫ u, B.indicator (fun _ ↦ (n : ℝ)) u ∂μU) +
            2 * Real.exp (3 / 2 : ℝ) * ∫ u, T u ∂μU := by
            rw [integral_add ((integrable_const (n : ℝ)).indicator hB_meas) (hT_int.const_mul _),
              integral_const_mul]
        _ = (n : ℝ) * μU.real B + 2 * Real.exp (3 / 2 : ℝ) * ∫ u, T u ∂μU := by
            rw [integral_indicator_const _ hB_meas, smul_eq_mul, mul_comm]
        _ ≤ (n : ℝ) * μU.real B +
            2 * Real.exp (3 / 2 : ℝ) * (Real.sqrt (n : ℝ) * tailSqrtSum f (2 * ε)) :=
            add_le_add le_rfl
              (mul_le_mul_of_nonneg_left hT_le' (by positivity : 0 ≤ 2 * Real.exp (3 / 2 : ℝ)))
        _ = (n : ℝ) * μU.real B +
            2 * Real.exp (3 / 2 : ℝ) * Real.sqrt (n : ℝ) * tailSqrtSum f (2 * ε) := by ring
    have hdkw := dkw_uniform_order_statistics_pi hn1 (by linarith [hε.1] : 0 ≤ ε / 2)
    have hdkw' : μU.real B ≤ 2 * Real.exp (-(ε ^ 2 / 2) * (n : ℝ)) := by
      convert hdkw using 3; ring
    have htotal : (n : ℝ) * μU.real B ≤ 2 * (n : ℝ) * Real.exp (-(ε ^ 2 / 2) * (n : ℝ)) := by
      have := mul_le_mul_of_nonneg_left hdkw' hn_pos.le; linarith
    rw [div_le_iff₀ hsq_pos]
    calc
      ∫ u, (let _ : MeasurableSpace (Equiv.Perm (Fin n)) := ⊤
          ∫ σ, (restrictedLIS σ S : ℝ) ∂luceMeasure (fun i ↦ f (u (Tuple.sort u i)))) ∂μU
        ≤ 2 * (n : ℝ) * Real.exp (-(ε ^ 2 / 2) * (n : ℝ)) +
            2 * Real.exp (3 / 2 : ℝ) * Real.sqrt (n : ℝ) * tailSqrtSum f (2 * ε) := by linarith
      _ = (2 * Real.sqrt (n : ℝ) * Real.exp (-(ε ^ 2 / 2) * (n : ℝ)) +
            2 * Real.exp (3 / 2 : ℝ) * tailSqrtSum f (2 * ε)) * Real.sqrt (n : ℝ) := by
          have hnsq : 2 * (n : ℝ) = 2 * Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) := by
            rw [mul_assoc, Real.mul_self_sqrt hn_pos.le]
          rw [hnsq]; ring
  · have hzero : Tendsto (fun n : ℕ ↦
        2 * Real.sqrt (n : ℝ) * Real.exp (-(ε ^ 2 / 2) * (n : ℝ))) atTop (𝓝 0) := by
      have hc : 0 < ε ^ 2 / 2 := div_pos (pow_pos hε.1 2) zero_lt_two
      simpa [mul_assoc] using (tendsto_sqrt_mul_exp_neg_zero hc).const_mul 2
    simpa using hzero.add tendsto_const_nhds

/-! ### Section 4: Summability of $\sqrt{p_k}$ from the $\sqrt{n}$ Regime -/

/-- Under convexity of $-\log f$, the $\sqrt{n}$ growth-rate assumption
$\mathbb{E}[\mathrm{LIS}(\tau_n)] \asymp \sqrt{n}$ implies $\sum_{k=0}^\infty \sqrt{p_k} < \infty$
(combining Theorem 2.1, Proposition 2.4, and Lemma 2.8). -/
theorem summable_sqrt_levelMeasure_of_asymp_sqrt {f : ℝ → ℝ}
    (hf_pos : ∀ t ∈ Ico (0 : ℝ) 1, 0 < f t)
    (hf_anti : AntitoneOn f (Ico (0 : ℝ) 1)) (hf0 : f 0 = 1)
    (hconv : ConvexOn ℝ (Ico (0 : ℝ) 1) (fun t ↦ -Real.log (f t)))
    (hasymp : AsympEq (fun n : {n : ℕ // 1 ≤ n} ↦ luceExpectedLIS (canonicalWeights f n.1))
      (fun n ↦ Real.sqrt (n.1 : ℝ))) :
    Summable (fun k : ℕ ↦ Real.sqrt (levelMeasure f k)) := by
  have hp_anti := convex_neg_log_imp_antitone_levelMeasure hf_pos hf_anti hf0 hconv
  have hp_sum := (tsum_levelMeasure_eq_one hf_pos hf_anti hf0).1
  obtain ⟨C₁, hC₁, hluce⟩ := asympEq_def .. |>.mp luceExpectedLIS_asymp_growthSum
  have hL_G : AsympEq (fun n : {n : ℕ // 1 ≤ n} ↦ luceExpectedLIS (canonicalWeights f n.1))
      (fun n ↦ growthSum (canonicalWeights f n.1)) := by
    rw [asympEq_def]
    refine ⟨C₁, hC₁, fun ⟨n, hn⟩ ↦ ?_⟩
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have hmem : ∀ i : Fin n, ((i : ℝ) / (n : ℝ)) ∈ Ico (0 : ℝ) 1 := fun i ↦
      ⟨div_nonneg (Nat.cast_nonneg _) hn_pos.le,
        (div_lt_one hn_pos).mpr (by exact_mod_cast i.isLt)⟩
    have hanti : Antitone (canonicalWeights f n) := fun a b hab ↦ by
      rw [canonicalWeights_apply, canonicalWeights_apply]
      exact hf_anti (hmem a) (hmem b) (div_le_div_of_nonneg_right (Nat.cast_le.mpr hab) hn_pos.le)
    have hpos : ∀ i : Fin n, 0 < canonicalWeights f n i := fun i ↦ by
      rw [canonicalWeights_apply]; exact hf_pos _ (hmem i)
    exact hluce ⟨n, ⟨canonicalWeights f n, hanti, hpos⟩⟩
  have hG_psi := growthSum_canonicalWeights_asymp_psiFn hf_pos hf_anti hf0 hp_anti
  have hpsi_sqrt : AsympEq (fun n : {n : ℕ // 1 ≤ n} ↦ psiFn f n.1)
      (fun n ↦ Real.sqrt (n.1 : ℝ)) :=
    (hG_psi.symm.trans hL_G.symm).trans hasymp
  obtain ⟨C, hC_pos, hC⟩ := asympEq_def .. |>.mp hpsi_sqrt
  exact (psiFn_isBigO_sqrt_iff_summable_sqrt hp_sum).mp
    ⟨C, hC_pos, fun n hn ↦ (hC ⟨n, hn⟩).2⟩

end Papers.arxiv_2610_30382
