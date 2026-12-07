module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antonino Favano, Mohammadamin Baniasadi,
   Ian Zieder, Luca Barletta, Alex Dytso, "The Binomial Channel: On Capacity, Optimal Inputs,
   and Beta-Binomial Approximation", arXiv:2607.02683 (v2), https://arxiv.org/abs/2607.02683v2.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_02683.BetaBinomialMixtures
public import Papers.arxiv_2607_02683.CapacityBounds
public import Papers.arxiv_2607_02683.Defs
public import Papers.arxiv_2607_02683.EntropyBounds
public import Papers.arxiv_2607_02683.ReferencePartition
public import Papers.arxiv_2607_02683.Structure

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Real.Pi.Wallis
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import TauCeti.Analysis.SpecialFunctions.Gamma.Real
import TauCeti.Probability.Distributions.Arcsine.PDF

/-!
# Optimal-to-Reference Output Ratio and Reference KL Bounds

Kernel unimodality, arcsine change-of-variables Darboux upper bound on the uniform reference
partition (Lemma `\label{lem:upper_sum_partition}`, Eq. `\label{eq:upper_sum_uniform_constant}`),
mode-vs-reference bound (`eq:mode_vs_reference`), absolute constant `cStar` ($c_\star \approx
0.02300399$), and the optimal-output ratio and KL divergence theorem
(`\label{thm:optimal-output}`, Eqs. `\label{eq:lower_bound_ratio_output_dist}` and
`\label{eq:upper_gap}`) for Favano, Baniasadi, Zieder, Barletta, and Dytso
(`arXiv:2607.02683v2`, Section VI-H and Appendix H), formalized under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2607_02683

open Filter InformationTheory MeasureTheory ProbabilityTheory Real Set TauCeti.Probability
open scoped ENNReal NNReal ProbabilityTheory Real Topology unitInterval

/-! ### 1. Binomial kernel unimodality and arcsine coordinate integral -/

private noncomputable def binFn (n y : ℕ) (x : ℝ) : ℝ :=
  (n.choose y : ℝ) * x ^ y * (1 - x) ^ (n - y)

private lemma continuous_binFn (n y : ℕ) : Continuous (binFn n y) := by
  change Continuous fun x : ℝ ↦ (n.choose y : ℝ) * x ^ y * (1 - x) ^ (n - y)
  fun_prop

private lemma binFn_nonneg {n y : ℕ} {x : ℝ} (hx : x ∈ Icc 0 1) : 0 ≤ binFn n y x :=
  mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hx.1 y))
    (pow_nonneg (sub_nonneg.mpr hx.2) (n - y))

private lemma monotoneOn_binFn {n y : ℕ} (hn : 1 ≤ n) (hy : y ≤ n) :
    MonotoneOn (binFn n y) (Icc 0 ((y : ℝ) / n)) := by
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  rcases eq_or_lt_of_le (Nat.zero_le y) with rfl | hy0
  · intro a ha b hb _
    simp only [Nat.cast_zero, zero_div] at ha hb
    have hab : a = b := by linarith [ha.1, ha.2, hb.1, hb.2]
    rw [hab]
  · rcases eq_or_lt_of_le hy with rfl | hyn
    · intro a ha b _ hab
      dsimp only [binFn]
      simp only [Nat.choose_self, Nat.cast_one, one_mul, Nat.sub_self, pow_zero, mul_one]
      exact pow_le_pow_left₀ ha.1 hab y
    · have hy1 : 1 ≤ y := hy0
      have hny1 : 1 ≤ n - y := Nat.sub_pos_of_lt hyn
      have hy_div_le : (y : ℝ) / n ≤ 1 := (div_le_one hn0).mpr (mod_cast hy)
      have hfn : binFn n y = fun z : ℝ ↦ (n.choose y : ℝ) * (z ^ y * (1 - z) ^ (n - y)) :=
        funext fun z ↦ by unfold binFn; ring
      have hd : ∀ x : ℝ, HasDerivAt (binFn n y)
          ((n.choose y : ℝ) * x ^ (y - 1) * (1 - x) ^ (n - y - 1) * ((y : ℝ) - n * x)) x :=
        fun x ↦ by
          have hd1 : HasDerivAt (fun z : ℝ ↦ z ^ y) ((y : ℝ) * x ^ (y - 1)) x := by
            simpa using hasDerivAt_pow y x
          have h1z : HasDerivAt (fun z : ℝ ↦ (1 : ℝ) - z) (-1) x := by
            simpa using (hasDerivAt_const x (1 : ℝ)).fun_sub (hasDerivAt_id' x)
          have hd2 : HasDerivAt (fun z : ℝ ↦ (1 - z) ^ (n - y))
              (-(((n - y : ℕ) : ℝ) * (1 - x) ^ (n - y - 1))) x :=
            ((hasDerivAt_pow (n - y) (1 - x)).comp x h1z).congr_deriv (by ring)
          have hmul := (hd1.mul hd2).const_mul (n.choose y : ℝ)
          rw [hfn]
          refine hmul.congr_deriv ?_
          have hxy : x ^ y = x ^ (y - 1) * x := by
            conv_lhs => rw [show y = (y - 1) + 1 by omega, pow_succ]
          have h1xy : (1 - x) ^ (n - y) = (1 - x) ^ (n - y - 1) * (1 - x) := by
            conv_lhs => rw [show n - y = (n - y - 1) + 1 by omega, pow_succ]
          have hcast : ((n - y : ℕ) : ℝ) = (n : ℝ) - (y : ℝ) := Nat.cast_sub hy
          rw [hxy, h1xy, hcast]; ring
      refine monotoneOn_of_deriv_nonneg (convex_Icc 0 ((y : ℝ) / n))
        (continuous_binFn n y).continuousOn
        (fun x _ ↦ (hd x).differentiableAt.differentiableWithinAt) fun x hx ↦ ?_
      rw [interior_Icc] at hx
      rw [(hd x).deriv]
      have hx1 : 0 ≤ 1 - x := by linarith [hx.2, hy_div_le]
      have hyx : 0 ≤ (y : ℝ) - (n : ℝ) * x := by
        have hlt := (lt_div_iff₀ hn0).mp hx.2; linarith
      exact mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _)
        (pow_nonneg hx.1.le _)) (pow_nonneg hx1 _)) hyx

private lemma antitoneOn_binFn {n y : ℕ} (hn : 1 ≤ n) (hy : y ≤ n) :
    AntitoneOn (binFn n y) (Icc ((y : ℝ) / n) 1) := by
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  rcases eq_or_lt_of_le (Nat.zero_le y) with rfl | hy0
  · intro a ha b hb hab
    dsimp only [binFn]
    simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero, mul_one, one_mul, tsub_zero]
    exact pow_le_pow_left₀ (sub_nonneg.mpr hb.2) (by linarith) n
  · rcases eq_or_lt_of_le hy with rfl | hyn
    · intro a ha b hb _
      rw [div_self hn0.ne'] at ha hb
      have hab : a = b := by linarith [ha.1, ha.2, hb.1, hb.2]
      rw [hab]
    · have hy_div_nn : 0 ≤ (y : ℝ) / n := by positivity
      have hfn : binFn n y = fun z : ℝ ↦ (n.choose y : ℝ) * (z ^ y * (1 - z) ^ (n - y)) :=
        funext fun z ↦ by unfold binFn; ring
      have hd : ∀ x : ℝ, HasDerivAt (binFn n y)
          ((n.choose y : ℝ) * x ^ (y - 1) * (1 - x) ^ (n - y - 1) * ((y : ℝ) - n * x)) x :=
        fun x ↦ by
          have hd1 : HasDerivAt (fun z : ℝ ↦ z ^ y) ((y : ℝ) * x ^ (y - 1)) x := by
            simpa using hasDerivAt_pow y x
          have h1z : HasDerivAt (fun z : ℝ ↦ (1 : ℝ) - z) (-1) x := by
            simpa using (hasDerivAt_const x (1 : ℝ)).fun_sub (hasDerivAt_id' x)
          have hd2 : HasDerivAt (fun z : ℝ ↦ (1 - z) ^ (n - y))
              (-(((n - y : ℕ) : ℝ) * (1 - x) ^ (n - y - 1))) x :=
            ((hasDerivAt_pow (n - y) (1 - x)).comp x h1z).congr_deriv (by ring)
          have hmul := (hd1.mul hd2).const_mul (n.choose y : ℝ)
          rw [hfn]
          refine hmul.congr_deriv ?_
          have hxy : x ^ y = x ^ (y - 1) * x := by
            conv_lhs => rw [show y = (y - 1) + 1 by omega, pow_succ]
          have h1xy : (1 - x) ^ (n - y) = (1 - x) ^ (n - y - 1) * (1 - x) := by
            conv_lhs => rw [show n - y = (n - y - 1) + 1 by omega, pow_succ]
          have hcast : ((n - y : ℕ) : ℝ) = (n : ℝ) - (y : ℝ) := Nat.cast_sub hy
          rw [hxy, h1xy, hcast]; ring
      refine antitoneOn_of_deriv_nonpos (convex_Icc ((y : ℝ) / n) 1)
        (continuous_binFn n y).continuousOn
        (fun x _ ↦ (hd x).differentiableAt.differentiableWithinAt) fun x hx ↦ ?_
      rw [interior_Icc] at hx
      rw [(hd x).deriv]
      have hx0 : 0 ≤ x := hy_div_nn.trans hx.1.le
      have hx1 : 0 ≤ 1 - x := sub_nonneg.mpr hx.2.le
      have hyx : (y : ℝ) - (n : ℝ) * x ≤ 0 := by
        have hlt := (div_lt_iff₀ hn0).mp hx.1; linarith
      exact mul_nonpos_of_nonneg_of_nonpos
        (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hx0 _)) (pow_nonneg hx1 _)) hyx

private noncomputable def arcPhi (t : ℝ) : ℝ := Real.sin (t * Real.pi / 2) ^ 2

private lemma arcPhi_mem_Icc {t : ℝ} : arcPhi t ∈ Icc 0 1 := by
  refine ⟨sq_nonneg _, ?_⟩
  have h1 := Real.sin_le_one (t * Real.pi / 2)
  have h2 := Real.neg_one_le_sin (t * Real.pi / 2)
  unfold arcPhi
  nlinarith

private lemma arcPhi_mem_Ioo {t : ℝ} (ht : t ∈ Ioo 0 1) : arcPhi t ∈ Ioo 0 1 := by
  have harg0 : 0 < t * Real.pi / 2 := by positivity [ht.1, pi_pos]
  have harg_lt : t * Real.pi / 2 < Real.pi / 2 := by nlinarith [ht.2, pi_pos]
  have hs0 : 0 < Real.sin (t * Real.pi / 2) :=
    Real.sin_pos_of_pos_of_lt_pi harg0 (by linarith [pi_pos])
  have hs1 : Real.sin (t * Real.pi / 2) < 1 := by
    rw [← Real.sin_pi_div_two]
    exact Real.strictMonoOn_sin ⟨by linarith [pi_pos], by linarith [pi_pos]⟩
      ⟨by linarith [pi_pos], le_rfl⟩ harg_lt
  exact ⟨pow_pos hs0 2, by unfold arcPhi; nlinarith⟩

private lemma hasDerivAt_arcPhi (t : ℝ) :
    HasDerivAt arcPhi (Real.pi / 2 * Real.sin (t * Real.pi)) t := by
  have harg : HasDerivAt (fun s : ℝ ↦ s * Real.pi / 2) (Real.pi / 2) t := by
    simpa using ((hasDerivAt_id' t).mul_const Real.pi).div_const 2
  have hsin := (Real.hasDerivAt_sin (t * Real.pi / 2)).comp t harg
  have hsq : HasDerivAt (fun s : ℝ ↦ Real.sin (s * Real.pi / 2) ^ 2)
      (2 * Real.sin (t * Real.pi / 2) * (Real.cos (t * Real.pi / 2) * (Real.pi / 2))) t := by
    simpa using hsin.fun_pow 2
  refine hsq.congr_deriv ?_
  have h2 := Real.sin_two_mul (t * Real.pi / 2)
  rw [show 2 * (t * Real.pi / 2) = t * Real.pi by ring] at h2
  rw [h2]; ring

private lemma strictMonoOn_arcPhi : StrictMonoOn arcPhi (Icc 0 1) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc 0 1)
    (by change Continuous fun t : ℝ ↦ Real.sin (t * Real.pi / 2) ^ 2
        fun_prop : Continuous arcPhi).continuousOn fun t ht ↦ ?_
  rw [interior_Icc] at ht
  rw [(hasDerivAt_arcPhi t).deriv]
  exact mul_pos (by positivity [pi_pos])
    (Real.sin_pos_of_pos_of_lt_pi (mul_pos ht.1 pi_pos) (by nlinarith [ht.2, pi_pos]))

private lemma image_arcPhi_Ioo : arcPhi '' Ioo 0 1 = Ioo 0 1 := by
  refine Set.Subset.antisymm (fun _ ⟨t, ht, h⟩ ↦ h ▸ arcPhi_mem_Ioo ht) fun u hu ↦ ?_
  have hs0 : 0 < √u := Real.sqrt_pos.mpr hu.1
  have hs1 : √u < 1 := (Real.sqrt_lt' one_pos).mpr (by linarith [hu.2])
  let t : ℝ := 2 / Real.pi * Real.arcsin √u
  have ha0 : 0 < Real.arcsin √u := Real.arcsin_pos.mpr hs0
  have ha1 : Real.arcsin √u < Real.pi / 2 := Real.arcsin_lt_pi_div_two.mpr hs1
  refine ⟨t, ⟨mul_pos (by positivity [pi_pos]) ha0, ?_⟩, ?_⟩
  · have hlt := mul_lt_mul_of_pos_left ha1 (show 0 < 2 / Real.pi by positivity [pi_pos])
    rwa [show 2 / Real.pi * (Real.pi / 2) = 1 by field_simp [pi_ne_zero]] at hlt
  · dsimp [arcPhi, t]
    rw [show 2 / Real.pi * Real.arcsin √u * Real.pi / 2 = Real.arcsin √u by
        field_simp [pi_ne_zero],
      Real.sin_arcsin (by linarith) hs1.le, Real.sq_sqrt hu.1.le]

private lemma arcsinePDFReal_arcPhi_mul_deriv {t : ℝ} (ht : t ∈ Ioo 0 1) :
    |Real.pi / 2 * Real.sin (t * Real.pi)| * arcsinePDFReal (arcPhi t) = 1 := by
  have htpi : 0 < Real.sin (t * Real.pi) :=
    Real.sin_pos_of_pos_of_lt_pi (mul_pos ht.1 pi_pos) (by nlinarith [ht.2, pi_pos])
  have hderiv_pos : 0 < Real.pi / 2 * Real.sin (t * Real.pi) :=
    mul_pos (by positivity [pi_pos]) htpi
  have h1sub : 1 - arcPhi t = Real.cos (t * Real.pi / 2) ^ 2 := by
    dsimp [arcPhi]; linarith [Real.sin_sq_add_cos_sq (t * Real.pi / 2)]
  have hprod : arcPhi t * (1 - arcPhi t) = (Real.sin (t * Real.pi) / 2) ^ 2 := by
    rw [h1sub]; dsimp [arcPhi]
    have h2 := Real.sin_two_mul (t * Real.pi / 2)
    rw [show 2 * (t * Real.pi / 2) = t * Real.pi by ring] at h2
    nlinarith
  have hsqrt : √(arcPhi t * (1 - arcPhi t)) = Real.sin (t * Real.pi) / 2 := by
    rw [hprod, Real.sqrt_sq (by positivity)]
  rw [abs_of_pos hderiv_pos, arcsinePDFReal_of_mem (arcPhi_mem_Ioo ht), hsqrt]
  field_simp [pi_ne_zero]
  rw [mul_comm Real.pi t, div_self htpi.ne']

private lemma integral_binFn_arcPhi_eq_refOutputMeasure (n y : ℕ) :
    ∫ t in (0 : ℝ)..1, binFn n y (arcPhi t) = (refOutputMeasure n).real {y} := by
  have hcont : Continuous (binFn n y) := continuous_binFn n y
  have h1 : (refOutputMeasure n).real {y} =
      ∫ x : unitInterval, binFn n y (x : ℝ) ∂refInputMeasure := by
    rw [← binomialOutput_refInputMeasure n, binomialOutput_real_singleton]; rfl
  have h2 : ∫ x : unitInterval, binFn n y (x : ℝ) ∂refInputMeasure =
      ∫ u : ℝ, binFn n y u ∂arcsineMeasure := by
    rw [← map_subtype_val_refInputMeasure,
      integral_map measurable_subtype_coe.aemeasurable hcont.aestronglyMeasurable]
  have h3 : ∫ u : ℝ, binFn n y u ∂arcsineMeasure =
      ∫ u : ℝ, arcsinePDFReal u * binFn n y u ∂volume := by
    rw [arcsineMeasure_eq_withDensity,
      integral_withDensity_eq_integral_toReal_smul measurable_arcsinePDF
        (Eventually.of_forall fun u ↦ by rw [arcsinePDF_eq_ofReal]; exact ENNReal.ofReal_lt_top)]
    simp_rw [toReal_arcsinePDF, smul_eq_mul]
  have h4 : (fun u : ℝ ↦ arcsinePDFReal u * binFn n y u) =
      Set.indicator (Ioo 0 1) (fun u : ℝ ↦ arcsinePDFReal u * binFn n y u) := by
    ext u
    by_cases hu : u ∈ Ioo 0 1
    · rw [Set.indicator_of_mem hu]
    · rw [Set.indicator_of_notMem hu, arcsinePDFReal_of_notMem hu, zero_mul]
  have h5 : ∫ u : ℝ, arcsinePDFReal u * binFn n y u ∂volume =
      ∫ u in Ioo 0 1, arcsinePDFReal u * binFn n y u := by
    conv_lhs => rw [h4]
    exact integral_indicator measurableSet_Ioo
  have h6 : ∫ u in Ioo 0 1, arcsinePDFReal u * binFn n y u =
      ∫ t in Ioo 0 1, binFn n y (arcPhi t) := by
    conv_lhs => rw [← image_arcPhi_Ioo]
    rw [MeasureTheory.integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo
      (fun t _ ↦ (hasDerivAt_arcPhi t).hasDerivWithinAt)
      (strictMonoOn_arcPhi.injOn.mono Set.Ioo_subset_Icc_self)]
    refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
    rw [smul_eq_mul, ← mul_assoc, arcsinePDFReal_arcPhi_mul_deriv ht, one_mul]
  have h7 : ∫ t in Ioo 0 1, binFn n y (arcPhi t) = ∫ t in (0 : ℝ)..1, binFn n y (arcPhi t) := by
    rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
  linarith [h1, h2, h3, h5, h6, h7]

/-! ### 2. Darboux unimodal sum over the reference partition (`lem:upper_sum_partition`) -/

private lemma refPartitionPt_lt_succ {n j : ℕ} (hn : 1 ≤ n) (hj : j < refPartitionN n) :
    refPartitionPt n j < refPartitionPt n (j + 1) := by
  have hN0 : (0 : ℝ) < refPartitionN n := Nat.cast_pos.mpr (refPartitionN_pos hn)
  have hlt_a : (j : ℝ) * Real.pi / (2 * (refPartitionN n : ℝ)) <
      ((j + 1 : ℕ) : ℝ) * Real.pi / (2 * (refPartitionN n : ℝ)) := by
    gcongr; norm_num
  have hj_nn : 0 ≤ (j : ℝ) * Real.pi / (2 * (refPartitionN n : ℝ)) := by positivity [pi_pos]
  have hj1_le : ((j + 1 : ℕ) : ℝ) * Real.pi / (2 * (refPartitionN n : ℝ)) ≤ Real.pi / 2 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have : ((j + 1 : ℕ) : ℝ) ≤ refPartitionN n := mod_cast hj
    nlinarith [pi_pos]
  have hs0 : 0 ≤ Real.sin ((j : ℝ) * Real.pi / (2 * (refPartitionN n : ℝ))) :=
    Real.sin_nonneg_of_mem_Icc ⟨hj_nn, by linarith [hlt_a, hj1_le, pi_pos]⟩
  have hs_lt : Real.sin ((j : ℝ) * Real.pi / (2 * (refPartitionN n : ℝ))) <
      Real.sin (((j + 1 : ℕ) : ℝ) * Real.pi / (2 * (refPartitionN n : ℝ))) :=
    Real.strictMonoOn_sin ⟨by linarith [hj_nn, pi_pos], by linarith [hlt_a, hj1_le]⟩
      ⟨by linarith [hj_nn, hlt_a, pi_pos], hj1_le⟩ hlt_a
  rw [refPartitionPt_def, refPartitionPt_def]
  nlinarith

private lemma nonempty_refPartitionSet {n j : ℕ} (hn : 1 ≤ n) (hj : j < refPartitionN n) :
    (refPartitionSet n j).Nonempty := by
  have hlt := refPartitionPt_lt_succ hn hj
  let m : ℝ := (refPartitionPt n j + refPartitionPt n (j + 1)) / 2
  have hm_mem : m ∈ Icc (0 : ℝ) 1 :=
    ⟨by dsimp only [m]; linarith [refPartitionPt_nonneg n j, refPartitionPt_nonneg n (j + 1)],
      by dsimp only [m]; linarith [refPartitionPt_le_one n j, refPartitionPt_le_one n (j + 1)]⟩
  let x : unitInterval := ⟨m, hm_mem⟩
  have hxU : x ∈ ⋃ k ∈ Finset.range (refPartitionN n), refPartitionSet n k := by
    rw [iUnion_refPartitionSet hn]; exact Set.mem_univ x
  simp only [Set.mem_iUnion, Finset.mem_range, exists_prop] at hxU
  obtain ⟨k, hk, hxk⟩ := hxU
  have hkb := mem_refPartitionSet_bounds hn hk hxk
  have hkj : k = j := by
    rcases lt_trichotomy k j with h1 | rfl | h2
    · exfalso
      have hle : refPartitionPt n (k + 1) ≤ refPartitionPt n j :=
        refPartitionPt_mono hn h1 hj.le
      have : m ≤ refPartitionPt n j := hkb.2.trans hle
      dsimp [m] at this; linarith
    · rfl
    · exfalso
      have hle : refPartitionPt n (j + 1) ≤ refPartitionPt n k :=
        refPartitionPt_mono hn h2 hk.le
      have : refPartitionPt n (j + 1) ≤ m := hle.trans hkb.1
      dsimp [m] at this; linarith
  exact ⟨x, hkj ▸ hxk⟩

private lemma bddAbove_binomialKernel_refPartitionSet (n j y : ℕ) :
    BddAbove (Set.range fun x : refPartitionSet n j ↦ (binomialKernel n x.1).real {y}) :=
  ⟨1, fun _ ⟨_, hx⟩ ↦ hx ▸ measureReal_le_one⟩

private lemma darboux_unimodal_aux {n y : ℕ} (hn : 1 ≤ n) (hy : y ≤ n) :
    ∑ j ∈ Finset.range (refPartitionN n),
        (⨆ x : refPartitionSet n j, (binomialKernel n x.1).real {y}) ≤
      (refPartitionN n : ℝ) * (refOutputMeasure n).real {y} +
        2 * binFn n y ((y : ℝ) / n) := by
  set N : ℕ := refPartitionN n
  have hN_pos : 0 < N := refPartitionN_pos hn
  have hN_r : (0 : ℝ) < N := Nat.cast_pos.mpr hN_pos
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  set p : ℝ := (y : ℝ) / n
  have hp_mem : p ∈ Icc (0 : ℝ) 1 := ⟨by positivity, (div_le_one hn0).mpr (mod_cast hy)⟩
  let pI : unitInterval := ⟨p, hp_mem⟩
  have hp_union : pI ∈ ⋃ j ∈ Finset.range N, refPartitionSet n j := by
    rw [iUnion_refPartitionSet hn]; exact Set.mem_univ pI
  simp only [Set.mem_iUnion, Finset.mem_range, exists_prop] at hp_union
  obtain ⟨m, hm_lt, hpm_mem⟩ := hp_union
  have hpm := mem_refPartitionSet_bounds hn hm_lt hpm_mem
  change refPartitionPt n m ≤ p ∧ p ≤ refPartitionPt n (m + 1) at hpm
  let f (t : ℝ) : ℝ := binFn n y (arcPhi t)
  let c (j : ℕ) : ℝ := (j : ℝ) / N
  have hf_cont : Continuous f := (continuous_binFn n y).comp
    (by change Continuous fun t : ℝ ↦ Real.sin (t * Real.pi / 2) ^ 2
        fun_prop : Continuous arcPhi)
  have hf_int (u v : ℝ) : IntervalIntegrable f volume u v := hf_cont.intervalIntegrable u v
  have hf_nn {t : ℝ} : 0 ≤ f t := binFn_nonneg arcPhi_mem_Icc
  have hca_eq (j : ℕ) : arcPhi (c j) = refPartitionPt n j := by
    dsimp [arcPhi, c]; rw [refPartitionPt_def]; congr 2; ring
  have hc_mono {j k : ℕ} (hjk : j ≤ k) : c j ≤ c k :=
    div_le_div_of_nonneg_right (Nat.cast_le.mpr hjk) hN_r.le
  have hc_le_one {j : ℕ} (hj : j ≤ N) : c j ≤ 1 :=
    (div_le_one hN_r).mpr (Nat.cast_le.mpr hj)
  have hc_step (j : ℕ) : c (j + 1) - c j = 1 / (N : ℝ) := by
    dsimp [c]; push_cast; field_simp [hN_r.ne']; ring
  have hf_mono_left {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ Icc 0 (c m)) (ht₂ : t₂ ∈ Icc 0 (c m)) (h12 : t₁ ≤ t₂) :
      f t₁ ≤ f t₂ := by
    have ha₁ : arcPhi t₁ ∈ Icc 0 p :=
      ⟨arcPhi_mem_Icc.1, (strictMonoOn_arcPhi.monotoneOn ⟨ht₁.1, ht₁.2.trans (hc_le_one hm_lt.le)⟩
        ⟨by dsimp [c]; positivity, hc_le_one hm_lt.le⟩ ht₁.2).trans ((hca_eq m).symm ▸ hpm.1)⟩
    have ha₂ : arcPhi t₂ ∈ Icc 0 p :=
      ⟨arcPhi_mem_Icc.1, (strictMonoOn_arcPhi.monotoneOn ⟨ht₂.1, ht₂.2.trans (hc_le_one hm_lt.le)⟩
        ⟨by dsimp [c]; positivity, hc_le_one hm_lt.le⟩ ht₂.2).trans ((hca_eq m).symm ▸ hpm.1)⟩
    exact monotoneOn_binFn hn hy ha₁ ha₂
      (strictMonoOn_arcPhi.monotoneOn ⟨ht₁.1, ht₁.2.trans (hc_le_one hm_lt.le)⟩
        ⟨ht₂.1, ht₂.2.trans (hc_le_one hm_lt.le)⟩ h12)
  have hf_anti_right {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ Icc (c (m + 1)) 1) (ht₂ : t₂ ∈ Icc (c (m + 1)) 1)
      (h12 : t₁ ≤ t₂) : f t₂ ≤ f t₁ := by
    have hc0 : 0 ≤ c (m + 1) := by dsimp [c]; positivity
    have ha₁ : arcPhi t₁ ∈ Icc p 1 :=
      ⟨hpm.2.trans ((hca_eq (m + 1)).symm ▸ strictMonoOn_arcPhi.monotoneOn
        ⟨hc0, hc_le_one hm_lt⟩ ⟨hc0.trans ht₁.1, ht₁.2⟩ ht₁.1), arcPhi_mem_Icc.2⟩
    have ha₂ : arcPhi t₂ ∈ Icc p 1 :=
      ⟨hpm.2.trans ((hca_eq (m + 1)).symm ▸ strictMonoOn_arcPhi.monotoneOn
        ⟨hc0, hc_le_one hm_lt⟩ ⟨hc0.trans ht₂.1, ht₂.2⟩ ht₂.1), arcPhi_mem_Icc.2⟩
    exact antitoneOn_binFn hn hy ha₁ ha₂
      (strictMonoOn_arcPhi.monotoneOn ⟨hc0.trans ht₁.1, ht₁.2⟩ ⟨hc0.trans ht₂.1, ht₂.2⟩ h12)
  set M : ℝ := binFn n y p
  have hf_le_M (t : ℝ) : f t ≤ M := by
    have h1 := binomialKernel_real_le_envelope hn hy ⟨arcPhi t, arcPhi_mem_Icc⟩
    rw [binomialKernel_real_singleton] at h1
    exact h1
  have hint_cell {u v : ℝ} (huv : u ≤ v) {C : ℝ} (hC : ∀ t ∈ Icc u v, C ≤ f t) :
      C * (v - u) ≤ ∫ t in u..v, f t := by
    have hc : ∫ _ in u..v, C = C * (v - u) := by
      rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm]
    rw [← hc]
    exact intervalIntegral.integral_mono_on huv intervalIntegrable_const (hf_int u v) hC
  have hint_nn {u v : ℝ} (huv : u ≤ v) : 0 ≤ ∫ t in u..v, f t :=
    intervalIntegral.integral_nonneg huv fun _ _ ↦ hf_nn
  let S (j : ℕ) : ℝ := ⨆ x : refPartitionSet n j, (binomialKernel n x.1).real {y}
  have hS_m : S m ≤ M := by
    have : Nonempty (refPartitionSet n m) := (nonempty_refPartitionSet hn hm_lt).to_subtype
    refine ciSup_le fun x ↦ ?_
    have h1 := binomialKernel_real_le_envelope hn hy x.1
    rw [binomialKernel_real_singleton] at h1
    rw [binomialKernel_real_singleton]
    exact h1
  have hS_left {j : ℕ} (hj : j < m) : S j ≤ f (c (j + 1)) := by
    have hjN : j < N := hj.trans hm_lt
    have : Nonempty (refPartitionSet n j) := (nonempty_refPartitionSet hn hjN).to_subtype
    refine ciSup_le fun x ↦ ?_
    have hxb := mem_refPartitionSet_bounds hn hjN x.2
    have hpt1 : refPartitionPt n (j + 1) ≤ refPartitionPt n m :=
      refPartitionPt_mono hn (by omega) hm_lt.le
    rw [binomialKernel_real_singleton]
    have h1 := monotoneOn_binFn hn hy ⟨unitInterval.nonneg x.1, hxb.2.trans (hpt1.trans hpm.1)⟩
      ⟨refPartitionPt_nonneg n (j + 1), hpt1.trans hpm.1⟩ hxb.2
    rwa [← hca_eq (j + 1)] at h1
  have hS_right {j : ℕ} (hj1 : m + 1 ≤ j) (hjN : j < N) : S j ≤ f (c j) := by
    have : Nonempty (refPartitionSet n j) := (nonempty_refPartitionSet hn hjN).to_subtype
    refine ciSup_le fun x ↦ ?_
    have hxb := mem_refPartitionSet_bounds hn hjN x.2
    have hpt1 : refPartitionPt n (m + 1) ≤ refPartitionPt n j :=
      refPartitionPt_mono hn hj1 hjN.le
    rw [binomialKernel_real_singleton]
    have h1 := antitoneOn_binFn hn hy ⟨hpm.2.trans hpt1, refPartitionPt_le_one n j⟩
      ⟨hpm.2.trans (hpt1.trans hxb.1), unitInterval.le_one x.1⟩ hxb.1
    rwa [← hca_eq j] at h1
  have hsplit : ∑ j ∈ Finset.range N, S j =
      (∑ j ∈ Finset.range m, S j) + S m + ∑ j ∈ Finset.Ico (m + 1) N, S j := by
    rw [← Nat.Ico_zero_eq_range, ← Finset.sum_Ico_consecutive S (Nat.zero_le m) hm_lt.le,
      Nat.Ico_zero_eq_range, Finset.sum_eq_sum_Ico_succ_bot hm_lt]
    ring
  let bL : ℝ := if 1 ≤ m then f (c m) else 0
  let bR : ℝ := if m + 1 < N then f (c (m + 1)) else 0
  have hleft_sum : ∑ j ∈ Finset.range m, S j ≤
      (N : ℝ) * (∫ t in (0 : ℝ)..c m, f t) + bL := by
    refine (Finset.sum_le_sum fun j hj ↦ hS_left (Finset.mem_range.mp hj)).trans ?_
    rcases eq_or_lt_of_le (Nat.zero_le m) with rfl | hm1
    · simp [bL, c]
    · have hm_pos : 1 ≤ m := hm1
      rw [show bL = f (c m) by simp [bL, hm_pos]]
      conv_lhs =>
        rw [show m = (m - 1) + 1 by omega, Finset.sum_range_succ, Nat.sub_add_cancel hm_pos]
      have hsub : ∑ j ∈ Finset.range (m - 1), f (c (j + 1)) ≤
          (N : ℝ) * ∫ t in (0 : ℝ)..c m, f t := by
        have hstep (j : ℕ) (hj : j ∈ Finset.range (m - 1)) :
            f (c (j + 1)) ≤ (N : ℝ) * ∫ t in c (j + 1)..c (j + 2), f t := by
          have hj' := Finset.mem_range.mp hj
          have hc12 : c (j + 1) ≤ c (j + 2) := hc_mono (show j + 1 ≤ j + 2 by omega)
          have hint := hint_cell hc12 (C := f (c (j + 1))) fun t ht ↦ hf_mono_left
            ⟨by dsimp [c]; positivity, hc_mono (show j + 1 ≤ m by omega)⟩
            ⟨(by dsimp [c]; positivity : 0 ≤ c (j + 1)).trans ht.1,
              ht.2.trans (hc_mono (show j + 2 ≤ m by omega))⟩
            ht.1
          rw [hc_step (j + 1), mul_one_div, div_le_iff₀ hN_r, mul_comm] at hint
          exact hint
        have hsum_le : ∑ j ∈ Finset.range (m - 1), f (c (j + 1)) ≤
            (N : ℝ) * ∑ j ∈ Finset.range (m - 1), ∫ t in c (j + 1)..c (j + 2), f t := by
          rw [Finset.mul_sum]; exact Finset.sum_le_sum hstep
        have htel : ∑ j ∈ Finset.range (m - 1), ∫ t in c (j + 1)..c (j + 2), f t =
            ∫ t in c 1..c m, f t := by
          have h := intervalIntegral.sum_integral_adjacent_intervals (a := fun k ↦ c (k + 1))
            (n := m - 1) (f := f) fun _ _ ↦ hf_int _ _
          simpa only [zero_add, show m - 1 + 1 = m by omega] using h
        have hadd : (∫ t in (0 : ℝ)..c 1, f t) + (∫ t in c 1..c m, f t) =
            ∫ t in (0 : ℝ)..c m, f t :=
          intervalIntegral.integral_add_adjacent_intervals (hf_int 0 (c 1)) (hf_int (c 1) (c m))
        have h01 : 0 ≤ ∫ t in (0 : ℝ)..c 1, f t := hint_nn (by dsimp [c]; positivity)
        have hadd' : (N : ℝ) * (∫ t in (0 : ℝ)..c 1, f t) + (N : ℝ) * (∫ t in c 1..c m, f t) =
            (N : ℝ) * ∫ t in (0 : ℝ)..c m, f t := by rw [← mul_add, hadd]
        have h01' : 0 ≤ (N : ℝ) * ∫ t in (0 : ℝ)..c 1, f t := mul_nonneg hN_r.le h01
        rw [htel] at hsum_le
        linarith
      linarith
  have hright_sum : ∑ j ∈ Finset.Ico (m + 1) N, S j ≤
      (N : ℝ) * (∫ t in c (m + 1)..1, f t) + bR := by
    refine (Finset.sum_le_sum fun j hj ↦
      hS_right (Finset.mem_Ico.mp hj).1 (Finset.mem_Ico.mp hj).2).trans ?_
    rcases eq_or_lt_of_le (Nat.succ_le_of_lt hm_lt) with hlast | hm_next
    · have hNN : m + 1 = N := hlast
      simp only [bR, hNN, lt_self_iff_false, ↓reduceIte, Finset.Ico_self, Finset.sum_empty,
        add_zero, c, div_self hN_r.ne', intervalIntegral.integral_same, mul_zero, le_refl]
    · rw [show bR = f (c (m + 1)) by simp [bR, hm_next], Finset.sum_eq_sum_Ico_succ_bot hm_next]
      have hreidx : ∑ j ∈ Finset.Ico (m + 2) N, f (c j) =
          ∑ k ∈ Finset.range (N - (m + 2)), f (c (k + m + 2)) := by
        refine Finset.sum_nbij' (fun j ↦ j - (m + 2)) (fun k ↦ k + (m + 2))
          (fun j hj ↦ Finset.mem_range.mpr (by have := Finset.mem_Ico.mp hj; omega))
          (fun k hk ↦ Finset.mem_Ico.mpr ⟨by omega, by have := Finset.mem_range.mp hk; omega⟩)
          (fun j hj ↦ by have := (Finset.mem_Ico.mp hj).1; omega)
          (fun _ _ ↦ by omega)
          (fun j hj ↦ by have := (Finset.mem_Ico.mp hj).1; congr 2; omega)
      have hsub : ∑ k ∈ Finset.range (N - (m + 2)), f (c (k + m + 2)) ≤
          (N : ℝ) * ∫ t in c (m + 1)..1, f t := by
        have hstep (k : ℕ) (hk : k ∈ Finset.range (N - (m + 2))) :
            f (c (k + m + 2)) ≤ (N : ℝ) * ∫ t in c (k + m + 1)..c (k + m + 2), f t := by
          have hk' := Finset.mem_range.mp hk
          have hc12 : c (k + m + 1) ≤ c (k + m + 2) :=
            hc_mono (show k + m + 1 ≤ k + m + 2 by omega)
          have hint := hint_cell hc12 (C := f (c (k + m + 2))) fun t ht ↦ hf_anti_right
            ⟨(hc_mono (show m + 1 ≤ k + m + 1 by omega)).trans ht.1,
              ht.2.trans (hc_le_one (show k + m + 2 ≤ N by omega))⟩
            ⟨hc_mono (show m + 1 ≤ k + m + 2 by omega), hc_le_one (show k + m + 2 ≤ N by omega)⟩
            ht.2
          have hc_eq : c (k + m + 2) - c (k + m + 1) = 1 / (N : ℝ) := by
            simpa only [Nat.add_assoc] using hc_step (k + m + 1)
          rw [hc_eq, mul_one_div, div_le_iff₀ hN_r, mul_comm] at hint
          exact hint
        have hsum_le : ∑ k ∈ Finset.range (N - (m + 2)), f (c (k + m + 2)) ≤
            (N : ℝ) * ∑ k ∈ Finset.range (N - (m + 2)),
              ∫ t in c (k + m + 1)..c (k + m + 2), f t := by
          rw [Finset.mul_sum]; exact Finset.sum_le_sum hstep
        have htel : ∑ k ∈ Finset.range (N - (m + 2)), ∫ t in c (k + m + 1)..c (k + m + 2), f t =
            ∫ t in c (m + 1)..c (N - 1), f t := by
          have h := intervalIntegral.sum_integral_adjacent_intervals
            (a := fun k ↦ c (k + (m + 1))) (n := N - (m + 2)) (f := f) fun _ _ ↦ hf_int _ _
          simp only [zero_add, show N - (m + 2) + (m + 1) = N - 1 by omega] at h
          refine (Finset.sum_congr rfl fun k _ ↦ ?_).trans h
          rw [show k + m + 1 = k + (m + 1) by omega,
            show k + m + 2 = k + 1 + (m + 1) by omega]
        have hadd : (∫ t in c (m + 1)..c (N - 1), f t) + (∫ t in c (N - 1)..1, f t) =
            ∫ t in c (m + 1)..1, f t :=
          intervalIntegral.integral_add_adjacent_intervals (hf_int _ _) (hf_int _ _)
        have htail : 0 ≤ ∫ t in c (N - 1)..1, f t := hint_nn (hc_le_one (Nat.sub_le N 1))
        have hadd' : (N : ℝ) * (∫ t in c (m + 1)..c (N - 1), f t) +
            (N : ℝ) * (∫ t in c (N - 1)..1, f t) = (N : ℝ) * ∫ t in c (m + 1)..1, f t := by
          rw [← mul_add, hadd]
        have htail' : 0 ≤ (N : ℝ) * ∫ t in c (N - 1)..1, f t := mul_nonneg hN_r.le htail
        rw [htel] at hsum_le
        linarith
      rw [hreidx]
      linarith
  have hbdry : bL + bR ≤ (N : ℝ) * (∫ t in c m..c (m + 1), f t) + M := by
    by_cases hm0 : m = 0
    · have hbL0 : bL = 0 := by simp [bL, hm0]
      have hbRM : bR ≤ M := by
        dsimp only [bR]; split_ifs
        · exact hf_le_M _
        · exact binFn_nonneg hp_mem
      have hmid0 : 0 ≤ ∫ t in c m..c (m + 1), f t := hint_nn (hc_mono (Nat.le_succ m))
      nlinarith
    · by_cases hm_last : m + 1 = N
      · have hbR0 : bR = 0 := by simp [bR, hm_last]
        have hbLM : bL ≤ M := by
          dsimp only [bL]; split_ifs
          · exact hf_le_M _
          · exact binFn_nonneg hp_mem
        have hmid0 : 0 ≤ ∫ t in c m..c (m + 1), f t := hint_nn (hc_mono (Nat.le_succ m))
        nlinarith
      · have hm1 : 1 ≤ m := Nat.pos_of_ne_zero hm0
        have hm_next : m + 1 < N := lt_of_le_of_ne hm_lt hm_last
        have hbL_eq : bL = f (c m) := by simp [bL, hm1]
        have hbR_eq : bR = f (c (m + 1)) := by simp [bR, hm_next]
        have hc0m : 0 ≤ c m := by dsimp [c]; positivity
        have hcm1 : c (m + 1) ≤ 1 := hc_le_one hm_next.le
        have hmin_le : min (f (c m)) (f (c (m + 1))) ≤
            (N : ℝ) * ∫ t in c m..c (m + 1), f t := by
          have hint := hint_cell (hc_mono (Nat.le_succ m))
              (C := min (f (c m)) (f (c (m + 1)))) fun t ht ↦ by
            rcases le_total (arcPhi t) p with hle | hge
            · refine (min_le_left _ _).trans ?_
              have ham : arcPhi (c m) ≤ arcPhi t :=
                strictMonoOn_arcPhi.monotoneOn ⟨hc0m, (hc_mono (Nat.le_succ m)).trans hcm1⟩
                  ⟨hc0m.trans ht.1, ht.2.trans hcm1⟩ ht.1
              exact monotoneOn_binFn hn hy ⟨arcPhi_mem_Icc.1, (hca_eq m).symm ▸ hpm.1⟩
                ⟨arcPhi_mem_Icc.1, hle⟩ ham
            · refine (min_le_right _ _).trans ?_
              have ham1 : arcPhi t ≤ arcPhi (c (m + 1)) :=
                strictMonoOn_arcPhi.monotoneOn ⟨hc0m.trans ht.1, ht.2.trans hcm1⟩
                  ⟨hc0m.trans (hc_mono (Nat.le_succ m)), hcm1⟩ ht.2
              exact antitoneOn_binFn hn hy ⟨hge, arcPhi_mem_Icc.2⟩
                ⟨hpm.2.trans (hca_eq (m + 1)).symm.le, arcPhi_mem_Icc.2⟩ ham1
          rw [hc_step m, mul_one_div, div_le_iff₀ hN_r, mul_comm] at hint
          exact hint
        have hmax_le : max (f (c m)) (f (c (m + 1))) ≤ M :=
          max_le (hf_le_M _) (hf_le_M _)
        linarith [min_add_max (f (c m)) (f (c (m + 1)))]
  have hint_total :
      (∫ t in (0 : ℝ)..c m, f t) + (∫ t in c m..c (m + 1), f t) + (∫ t in c (m + 1)..1, f t) =
        (refOutputMeasure n).real {y} := by
    rw [intervalIntegral.integral_add_adjacent_intervals (hf_int 0 (c m))
        (hf_int (c m) (c (m + 1))),
      intervalIntegral.integral_add_adjacent_intervals (hf_int 0 (c (m + 1)))
        (hf_int (c (m + 1)) 1),
      ← integral_binFn_arcPhi_eq_refOutputMeasure n y]
  have hint_total_mul :
      (N : ℝ) * (∫ t in (0 : ℝ)..c m, f t) + (N : ℝ) * (∫ t in c m..c (m + 1), f t) +
          (N : ℝ) * (∫ t in c (m + 1)..1, f t) =
        (N : ℝ) * (refOutputMeasure n).real {y} := by
    rw [← mul_add, ← mul_add, hint_total]
  change ∑ j ∈ Finset.range N, S j ≤ (N : ℝ) * (refOutputMeasure n).real {y} + 2 * M
  linarith only [hsplit, hleft_sum, hright_sum, hS_m, hbdry, hint_total_mul]

/-! ### 3. Mode-vs-reference bound and Lemma `lem:upper_sum_partition` -/

private noncomputable def wallisHalfRatio (m : ℕ) : ℝ :=
  Real.Gamma ((m : ℝ) + 1 / 2) / Real.Gamma ((m : ℝ) + 1)

private lemma wallisHalfRatio_pos (m : ℕ) : 0 < wallisHalfRatio m :=
  div_pos (Gamma_pos_of_pos (by positivity)) (Gamma_pos_of_pos (by positivity))

private lemma wallisHalfRatio_sq_mul :
    ∀ m : ℕ, ((m : ℝ) + 1 / 2) * wallisHalfRatio m ^ 2 = Real.pi / (2 * Wallis.W m)
  | 0 => by
    rw [wallisHalfRatio, Wallis.W]
    simp only [Nat.cast_zero, zero_add, Gamma_one, div_one, Finset.range_zero, Finset.prod_empty,
      mul_one, Gamma_one_half_eq, sq_sqrt pi_pos.le]
    ring
  | m + 1 => by
    have hsucc : wallisHalfRatio (m + 1) =
        (((m : ℝ) + 1 / 2) / ((m : ℝ) + 1)) * wallisHalfRatio m := by
      rw [wallisHalfRatio, wallisHalfRatio, Nat.cast_add, Nat.cast_one,
        show (m : ℝ) + 1 + 1 / 2 = (m + 1 / 2) + 1 by ring,
        Gamma_add_one (by positivity), Gamma_add_one (by positivity), mul_div_mul_comm]
    rw [hsucc, Wallis.W_succ, Nat.cast_add, Nat.cast_one]
    have halg : ((m : ℝ) + 1 + 1 / 2) * ((((m : ℝ) + 1 / 2) / ((m : ℝ) + 1)) *
        wallisHalfRatio m) ^ 2 =
        (((m : ℝ) + 3 / 2) * ((m : ℝ) + 1 / 2) / ((m : ℝ) + 1) ^ 2) *
          (((m : ℝ) + 1 / 2) * wallisHalfRatio m ^ 2) := by
      field_simp; ring
    rw [halg, wallisHalfRatio_sq_mul m]
    field_simp [(Wallis.W_pos m).ne']

private lemma mode_zero_le_two_sqrt_refOutputMeasure {n : ℕ} (hn : 1 ≤ n) :
    1 ≤ 2 * √(n : ℝ) * (refOutputMeasure n).real {0} := by
  rcases eq_or_lt_of_le hn with rfl | hn2
  · have h0 : (refOutputMeasure 1).real {0} = 1 / 2 := by
      rw [refOutputMeasure_real_singleton (Nat.zero_le 1)]
      simp only [Nat.cast_zero, zero_add, tsub_zero, Nat.cast_one]
      rw [show (1 : ℝ) + 1 / 2 = 1 / 2 + 1 by ring, Gamma_add_one (by norm_num),
        Gamma_one_half_eq, Gamma_one, show (1 : ℝ) + 1 = 2 by norm_num, Gamma_two]
      have hsq : √Real.pi * √Real.pi = Real.pi := Real.mul_self_sqrt pi_pos.le
      field_simp [pi_ne_zero]; nlinarith
    rw [h0]; norm_num
  · have href : (refOutputMeasure n).real {0} = wallisHalfRatio n / √Real.pi := by
      rw [refOutputMeasure_real_singleton (Nat.zero_le n), wallisHalfRatio]
      simp only [Nat.cast_zero, zero_add, tsub_zero, Gamma_one, Gamma_one_half_eq, mul_one]
      field_simp [pi_ne_zero, (sqrt_pos.mpr pi_pos).ne']
      rw [Real.sq_sqrt pi_pos.le]
    have hlb : 1 / √(Real.pi * ((n : ℝ) + 1 / 2)) ≤ wallisHalfRatio n / √Real.pi := by
      rw [sqrt_mul pi_pos.le, show (1 : ℝ) / (√Real.pi * √((n : ℝ) + 1 / 2)) =
        (1 / √((n : ℝ) + 1 / 2)) / √Real.pi by ring]
      refine div_le_div_of_nonneg_right ?_ (sqrt_pos.mpr pi_pos).le
      refine le_of_pow_le_pow_left₀ two_ne_zero (wallisHalfRatio_pos n).le ?_
      have hm : 0 < (n : ℝ) + 1 / 2 := by positivity
      rw [div_pow, one_pow, sq_sqrt hm.le, div_le_iff₀ hm, mul_comm, wallisHalfRatio_sq_mul n,
        one_le_div (mul_pos two_pos (Wallis.W_pos n))]
      linarith [Wallis.W_le n]
    have hpi4 : Real.pi * ((n : ℝ) + 1 / 2) ≤ 4 * (n : ℝ) := by
      have hn2r : (2 : ℝ) ≤ n := mod_cast hn2
      nlinarith [pi_lt_d2]
    have hsqrt_le : √(Real.pi * ((n : ℝ) + 1 / 2)) ≤ 2 * √(n : ℝ) := by
      calc √(Real.pi * ((n : ℝ) + 1 / 2)) ≤ √(4 * (n : ℝ)) := Real.sqrt_le_sqrt hpi4
        _ = 2 * √(n : ℝ) := by
          rw [sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have hinv : 1 / (2 * √(n : ℝ)) ≤ (refOutputMeasure n).real {0} :=
      (one_div_le_one_div_of_le (sqrt_pos.mpr (by positivity)) hsqrt_le).trans (href ▸ hlb)
    exact (div_le_iff₀' (by positivity)).mp (by simpa only [one_div] using hinv)

private lemma mode_le_two_sqrt_refOutputMeasure {n y : ℕ} (hn : 1 ≤ n) (hy : y ≤ n) :
    binFn n y ((y : ℝ) / n) ≤ 2 * √(n : ℝ) * (refOutputMeasure n).real {y} := by
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  rcases eq_or_lt_of_le (Nat.zero_le y) with rfl | hy0
  · simpa [binFn] using mode_zero_le_two_sqrt_refOutputMeasure hn
  · rcases eq_or_lt_of_le hy with hy_eq | hyn
    · have href : (refOutputMeasure n).real {y} = (refOutputMeasure n).real {0} := by
        rw [refOutputMeasure_real_singleton hy, refOutputMeasure_real_singleton (Nat.zero_le n),
          hy_eq]
        simp only [Nat.sub_self, Nat.cast_zero, tsub_zero]; ring
      rw [href, hy_eq, div_self hn0.ne', binFn]
      simpa [binFn] using mode_zero_le_two_sqrt_refOutputMeasure hn
    · have hny1 : 1 ≤ n - y := Nat.sub_pos_of_lt hyn
      have hy_r : (1 : ℝ) ≤ y := mod_cast hy0
      have hny_r : (1 : ℝ) ≤ ((n - y : ℕ) : ℝ) := mod_cast hny1
      have hM_le : binFn n y ((y : ℝ) / n) ≤
          √((n : ℝ) / (2 * Real.pi * (y : ℝ) * ((n - y : ℕ) : ℝ))) := by
        rw [binFn]; exact binomialEnvelope_le hy0 hyn
      have hq_lb := inv_pi_sqrt_half_le_refOutputMeasure hy
      have hden_pos : 0 < Real.pi * √(((y : ℝ) + 1 / 2) * (((n - y : ℕ) : ℝ) + 1 / 2)) :=
        mul_pos pi_pos (sqrt_pos.mpr (by positivity))
      have hM_q : binFn n y ((y : ℝ) / n) ≤
          (√((n : ℝ) / (2 * Real.pi * (y : ℝ) * ((n - y : ℕ) : ℝ))) *
            (Real.pi * √(((y : ℝ) + 1 / 2) * (((n - y : ℕ) : ℝ) + 1 / 2)))) *
            (refOutputMeasure n).real {y} := by
        calc binFn n y ((y : ℝ) / n)
            ≤ √((n : ℝ) / (2 * Real.pi * (y : ℝ) * ((n - y : ℕ) : ℝ))) * 1 := by linarith
          _ = (√((n : ℝ) / (2 * Real.pi * (y : ℝ) * ((n - y : ℕ) : ℝ))) *
                (Real.pi * √(((y : ℝ) + 1 / 2) * (((n - y : ℕ) : ℝ) + 1 / 2)))) *
                (1 / (Real.pi * √(((y : ℝ) + 1 / 2) * (((n - y : ℕ) : ℝ) + 1 / 2)))) := by
              field_simp [hden_pos.ne']
          _ ≤ _ := mul_le_mul_of_nonneg_left hq_lb (by positivity)
      have hrad_sq :
          (n : ℝ) / (2 * Real.pi * (y : ℝ) * ((n - y : ℕ) : ℝ)) *
            (Real.pi ^ 2 * (((y : ℝ) + 1 / 2) * (((n - y : ℕ) : ℝ) + 1 / 2))) ≤ 4 * (n : ℝ) := by
        have hy_half : (y : ℝ) + 1 / 2 ≤ (3 / 2 : ℝ) * (y : ℝ) := by linarith
        have hny_half : ((n - y : ℕ) : ℝ) + 1 / 2 ≤ (3 / 2 : ℝ) * ((n - y : ℕ) : ℝ) := by linarith
        have hprod : ((y : ℝ) + 1 / 2) * (((n - y : ℕ) : ℝ) + 1 / 2) ≤
            (9 / 4 : ℝ) * ((y : ℝ) * ((n - y : ℕ) : ℝ)) := by nlinarith
        have hpi9 : 9 * Real.pi / 8 ≤ 4 := by linarith [pi_lt_d2]
        rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
        have hnum : (n : ℝ) * (Real.pi ^ 2 * (((y : ℝ) + 1 / 2) * (((n - y : ℕ) : ℝ) + 1 / 2))) ≤
            (n : ℝ) * (Real.pi ^ 2 * ((9 / 4 : ℝ) * ((y : ℝ) * ((n - y : ℕ) : ℝ)))) := by
          gcongr
        have halg : (n : ℝ) * (Real.pi ^ 2 * ((9 / 4 : ℝ) * ((y : ℝ) * ((n - y : ℕ) : ℝ)))) =
            (9 * Real.pi / 8) * (n : ℝ) * (2 * Real.pi * (y : ℝ) * ((n - y : ℕ) : ℝ)) := by
          ring
        rw [halg] at hnum
        exact hnum.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hpi9 hn0.le)
          (by positivity))
      have hfac_eq :
          √((n : ℝ) / (2 * Real.pi * (y : ℝ) * ((n - y : ℕ) : ℝ))) *
            (Real.pi * √(((y : ℝ) + 1 / 2) * (((n - y : ℕ) : ℝ) + 1 / 2))) =
          √((n : ℝ) / (2 * Real.pi * (y : ℝ) * ((n - y : ℕ) : ℝ)) *
            (Real.pi ^ 2 * (((y : ℝ) + 1 / 2) * (((n - y : ℕ) : ℝ) + 1 / 2)))) := by
        symm
        rw [sqrt_mul (by positivity), sqrt_mul (sq_nonneg _), sqrt_sq pi_pos.le, mul_assoc]
      have hfac_le :
          √((n : ℝ) / (2 * Real.pi * (y : ℝ) * ((n - y : ℕ) : ℝ))) *
            (Real.pi * √(((y : ℝ) + 1 / 2) * (((n - y : ℕ) : ℝ) + 1 / 2))) ≤ 2 * √(n : ℝ) := by
        rw [hfac_eq]
        calc √((n : ℝ) / (2 * Real.pi * (y : ℝ) * ((n - y : ℕ) : ℝ)) *
              (Real.pi ^ 2 * (((y : ℝ) + 1 / 2) * (((n - y : ℕ) : ℝ) + 1 / 2))))
            ≤ √(4 * (n : ℝ)) := Real.sqrt_le_sqrt hrad_sq
          _ = 2 * √(n : ℝ) := by
            rw [sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num,
              Real.sqrt_sq (by norm_num)]
      exact hM_q.trans (mul_le_mul_of_nonneg_right hfac_le measureReal_nonneg)

/-- **Lemma (`\label{lem:upper_sum_partition}`, Eq. `\label{eq:upper_sum_uniform_constant}`)**:
for `1 ≤ n` and `y ≤ n`, the Darboux upper sum of $x \mapsto P_{Y \mid X}(y \mid x)$ over the
uniform arcsine partition `{refPartitionSet n j}` satisfies
$$\sum_{j = 0}^{N - 1} \sup_{x \in \mathcal{A}_j} P_{Y \mid X}(y \mid x)
  \le \left(\frac{5\pi}{2} + 6\right) \sqrt{n}\, P_{Y_r}(y).$$ -/
theorem sum_iSup_binomialKernel_refPartitionSet_le {n y : ℕ} (hn : 1 ≤ n) (hy : y ≤ n) :
    ∑ j ∈ Finset.range (refPartitionN n),
        (⨆ x : refPartitionSet n j, (binomialKernel n x.1).real {y}) ≤
      (5 * Real.pi / 2 + 6) * √(n : ℝ) * (refOutputMeasure n).real {y} := by
  have h1 := darboux_unimodal_aux hn hy
  have h2 := mode_le_two_sqrt_refOutputMeasure hn hy
  have hN := refPartitionN_le_five_pi_div_two_sqrt_add_two n
  have hsq1 : (1 : ℝ) ≤ √(n : ℝ) := Real.le_sqrt_of_sq_le (by norm_num; exact mod_cast hn)
  have hcoef : (refPartitionN n : ℝ) + 4 * √(n : ℝ) ≤ (5 * Real.pi / 2 + 6) * √(n : ℝ) := by
    linarith
  have hsum : (refPartitionN n : ℝ) * (refOutputMeasure n).real {y} +
      2 * (2 * √(n : ℝ) * (refOutputMeasure n).real {y}) =
      ((refPartitionN n : ℝ) + 4 * √(n : ℝ)) * (refOutputMeasure n).real {y} := by ring
  nlinarith [(measureReal_nonneg : 0 ≤ (refOutputMeasure n).real {y})]

/-! ### 4. Constant `cStar` and Theorem `\label{thm:optimal-output}` -/

/-- Absolute constant $c_\star = e^{-8/25} / (\sqrt{6 e / \pi} (5\pi / 2 + 6)) \approx 0.02300399$
from Theorem `\label{thm:optimal-output}`. -/
noncomputable def cStar : ℝ :=
  Real.exp (-8 / 25) / (√(6 * Real.exp 1 / Real.pi) * (5 * Real.pi / 2 + 6))

theorem cStar_def :
    cStar = Real.exp (-8 / 25) / (√(6 * Real.exp 1 / Real.pi) * (5 * Real.pi / 2 + 6)) := by rfl

theorem cStar_pos : 0 < cStar := by
  rw [cStar_def]
  exact div_pos (Real.exp_pos _) (mul_pos (Real.sqrt_pos.mpr (by positivity [pi_pos]))
    (by positivity [pi_pos]))

theorem cStar_inv_lt_44 : cStar⁻¹ < 44 := by
  rw [cStar_def, inv_div, div_eq_mul_inv, ← Real.exp_neg, show -(-8 / 25 : ℝ) = 8 / 25 by norm_num]
  have hexp_step : Real.exp (1 / 25 : ℝ) ≤ 25 / 24 := by
    have h1 := Real.add_one_le_exp (-1 / 25 : ℝ)
    have hmul := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (1 / 25 : ℝ)).le
    rw [← Real.exp_add, show (-1 / 25 : ℝ) + 1 / 25 = 0 by norm_num, Real.exp_zero] at hmul
    linarith
  have hexp_ub : Real.exp (8 / 25 : ℝ) ≤ (25 / 24 : ℝ) ^ 8 := by
    rw [show (8 / 25 : ℝ) = (8 : ℕ) * (1 / 25 : ℝ) by norm_num, Real.exp_nat_mul]
    exact pow_le_pow_left₀ (Real.exp_pos _).le hexp_step 8
  have hrad_lt : √(6 * Real.exp 1 / Real.pi) < 2.279 := by
    rw [Real.sqrt_lt' (by norm_num), div_lt_iff₀ pi_pos]
    nlinarith [Real.exp_one_lt_d9, Real.pi_gt_d4]
  have hpi_ub : 5 * Real.pi / 2 + 6 < 13.854 := by linarith [Real.pi_lt_d4]
  have hprod : √(6 * Real.exp 1 / Real.pi) * (5 * Real.pi / 2 + 6) < 2.279 * 13.854 :=
    mul_lt_mul'' hrad_lt hpi_ub (Real.sqrt_nonneg _) (by positivity [pi_pos])
  have hfin : (2.279 : ℝ) * 13.854 * (25 / 24 : ℝ) ^ 8 < 44 := by norm_num
  calc √(6 * Real.exp 1 / Real.pi) * (5 * Real.pi / 2 + 6) * Real.exp (8 / 25 : ℝ)
      ≤ (2.279 * 13.854) * (25 / 24 : ℝ) ^ 8 :=
        mul_le_mul hprod.le hexp_ub (Real.exp_pos _).le (by norm_num)
    _ < 44 := hfin

theorem cStar_gt_and_lt : (0.022 : ℝ) < cStar ∧ cStar < 0.024 := by
  have hinv_lt : cStar⁻¹ < 44 := cStar_inv_lt_44
  have hlow : (0.022 : ℝ) < cStar := by
    have h44 : (1 / 44 : ℝ) < (cStar⁻¹)⁻¹ := by
      simpa only [one_div] using inv_strictAnti₀ (inv_pos.mpr cStar_pos) hinv_lt
    rw [inv_inv] at h44
    linarith
  have hinv_gt : (42 : ℝ) < cStar⁻¹ := by
    rw [cStar_def, inv_div, div_eq_mul_inv, ← Real.exp_neg,
      show -(-8 / 25 : ℝ) = 8 / 25 by norm_num]
    have hexp_step : (26 / 25 : ℝ) ≤ Real.exp (1 / 25 : ℝ) := by
      linarith [Real.add_one_le_exp (1 / 25 : ℝ)]
    have hexp_lb : (26 / 25 : ℝ) ^ 8 ≤ Real.exp (8 / 25 : ℝ) := by
      rw [show (8 / 25 : ℝ) = (8 : ℕ) * (1 / 25 : ℝ) by norm_num, Real.exp_nat_mul]
      exact pow_le_pow_left₀ (by positivity) hexp_step 8
    have hrad_gt : (2.278 : ℝ) < √(6 * Real.exp 1 / Real.pi) := by
      refine Real.lt_sqrt_of_sq_lt ?_
      rw [lt_div_iff₀ pi_pos]
      nlinarith [Real.exp_one_gt_d9, Real.pi_lt_d4]
    have hpi_lb : 13.85375 < 5 * Real.pi / 2 + 6 := by linarith [Real.pi_gt_d4]
    have hprod : (2.278 : ℝ) * 13.85375 <
        √(6 * Real.exp 1 / Real.pi) * (5 * Real.pi / 2 + 6) :=
      mul_lt_mul'' hrad_gt hpi_lb (by norm_num) (by norm_num)
    have hfin : (42 : ℝ) < (2.278 : ℝ) * 13.85375 * (26 / 25 : ℝ) ^ 8 := by norm_num
    nlinarith [mul_le_mul hprod.le hexp_lb (by positivity)
      (mul_nonneg (Real.sqrt_nonneg _) (by positivity [pi_pos]))]
  have hhigh : cStar < 0.024 := by
    have h42 : (cStar⁻¹)⁻¹ < 1 / 42 := by
      simpa only [one_div] using inv_strictAnti₀ (by norm_num) hinv_gt
    rw [inv_inv] at h42
    linarith
  exact ⟨hlow, hhigh⟩

private lemma binomialCapacity_ge_half_log {n : ℕ} (hn : 1 ≤ n) :
    (1 / 2 : ℝ) * Real.log ((n : ℝ) * Real.pi / (6 * Real.exp 1)) ≤ binomialCapacity n := by
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hdig : Real.log (n : ℝ) ≤ Real.digamma ((n : ℝ) + 1) :=
    (Real.digamma_le_log_le hn0).2
  have hsq : 1 + √(3 * (n : ℝ) + 1) ≤ 3 * √(n : ℝ) := by
    have h1 : (1 : ℝ) ≤ √(n : ℝ) := Real.le_sqrt_of_sq_le (by norm_num; exact mod_cast hn)
    have h2 : √(3 * (n : ℝ) + 1) ≤ 3 * √(n : ℝ) - 1 := by
      refine Real.sqrt_le_iff.mpr ⟨by linarith, ?_⟩
      nlinarith [Real.mul_self_sqrt hn0.le]
    linarith
  have hlog_sub : Real.log (1 + √(3 * (n : ℝ) + 1)) ≤
      Real.log 3 + (1 / 2 : ℝ) * Real.log (n : ℝ) := by
    have hle := Real.log_le_log (by positivity) hsq
    rw [Real.log_mul (by norm_num) (Real.sqrt_pos.mpr hn0).ne', Real.log_sqrt hn0.le] at hle
    linarith
  have halg : Real.log (n : ℝ) - (Real.log 3 + (1 / 2 : ℝ) * Real.log (n : ℝ)) +
      (1 / 2 : ℝ) * Real.log (3 * Real.pi / (2 * Real.exp 1)) =
      (1 / 2 : ℝ) * Real.log ((n : ℝ) * Real.pi / (6 * Real.exp 1)) := by
    rw [Real.log_div (by positivity [pi_pos]) (by positivity),
      Real.log_mul (by norm_num) pi_pos.ne', Real.log_mul two_pos.ne' (Real.exp_pos 1).ne',
      Real.log_div (mul_pos hn0 pi_pos).ne' (by positivity),
      Real.log_mul hn0.ne' pi_pos.ne', Real.log_mul (by norm_num) (Real.exp_pos 1).ne',
      show (6 : ℝ) = 2 * 3 by norm_num, Real.log_mul two_pos.ne' (by norm_num)]
    ring
  linarith [binomialCapacity_ge_digamma n, hdig, hlog_sub, halg]

/-- **Theorem (`\label{thm:optimal-output}`, Part 1a)**: for all `1 ≤ n` and `y ≤ n`,
$P_{Y^\star}(y) \le c_\star^{-1} P_{Y_r}(y)$. -/
theorem optimalOutput_real_singleton_le_cStar_inv_mul_refOutputMeasure {n y : ℕ} (hn : 1 ≤ n)
    (hy : y ≤ n) :
    (optimalOutput n).real {y} ≤ cStar⁻¹ * (refOutputMeasure n).real {y} := by
  set N : ℕ := refPartitionN n
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  let f : unitInterval → ℝ := fun x ↦ (binomialKernel n x).real {y}
  have hf_cont : Continuous f := by dsimp [f]; simp_rw [binomialKernel_real_singleton]; fun_prop
  have hf_int : Integrable f (optimalInput n) :=
    hf_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hsum_ind (x : unitInterval) :
      (∑ j ∈ Finset.range N, (refPartitionSet n j).indicator f x) = f x := by
    have hxU : x ∈ ⋃ j ∈ Finset.range N, refPartitionSet n j := by
      rw [iUnion_refPartitionSet hn]; exact Set.mem_univ x
    simp only [Set.mem_iUnion, Finset.mem_range, exists_prop] at hxU
    obtain ⟨j₀, hj₀, hxj₀⟩ := hxU
    rw [Finset.sum_eq_single j₀
      (fun j hj hne ↦ Set.indicator_of_notMem
        (Set.disjoint_left.mp (pairwiseDisjoint_refPartitionSet hn
          hj (Finset.mem_range.mpr hj₀) hne) · hxj₀) f)
      (fun h ↦ False.elim (h (Finset.mem_range.mpr hj₀))), Set.indicator_of_mem hxj₀]
  have hdecomp : (optimalOutput n).real {y} =
      ∑ j ∈ Finset.range N, ∫ x, (refPartitionSet n j).indicator f x ∂optimalInput n := by
    rw [← binomialOutput_optimalInput, binomialOutput_real_singleton]
    simp_rw [← binomialKernel_real_singleton]
    change ∫ x, f x ∂optimalInput n = _
    rw [← integral_finsetSum (Finset.range N)
      (f := fun j x ↦ (refPartitionSet n j).indicator f x)
      fun j _ ↦ hf_int.indicator (measurableSet_refPartitionSet n j)]
    exact integral_congr_ae (Eventually.of_forall fun x ↦ (hsum_ind x).symm)
  let S (j : ℕ) : ℝ := ⨆ z : refPartitionSet n j, f z.1
  have hcell_int (j : ℕ) (hj : j < N) :
      ∫ x, (refPartitionSet n j).indicator f x ∂optimalInput n ≤
        (optimalInput n).real (refPartitionSet n j) * S j := by
    have hbdd := bddAbove_binomialKernel_refPartitionSet n j y
    have hpt (x : unitInterval) :
        (refPartitionSet n j).indicator f x ≤
          (refPartitionSet n j).indicator (fun _ ↦ S j) x := by
      by_cases hx : x ∈ refPartitionSet n j
      · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx]
        exact le_ciSup hbdd ⟨x, hx⟩
      · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx]
    have hint2 : Integrable ((refPartitionSet n j).indicator fun _ ↦ S j) (optimalInput n) :=
      (integrable_const (S j)).indicator (measurableSet_refPartitionSet n j)
    refine (integral_mono (hf_int.indicator (measurableSet_refPartitionSet n j)) hint2 hpt).trans_eq
      ?_
    rw [integral_indicator_const (S j) (measurableSet_refPartitionSet n j), smul_eq_mul]
  have hmass_sum : (optimalOutput n).real {y} ≤
      Real.exp (8 / 25 - binomialCapacity n) * ∑ j ∈ Finset.range N, S j := by
    rw [hdecomp, Finset.mul_sum]
    refine Finset.sum_le_sum fun j hj ↦ ?_
    have hj' := Finset.mem_range.mp hj
    have hS_nn : 0 ≤ S j := by
      obtain ⟨z, hz⟩ := nonempty_refPartitionSet hn hj'
      exact (measureReal_nonneg : 0 ≤ f z).trans
        (le_ciSup (bddAbove_binomialKernel_refPartitionSet n j y) ⟨z, hz⟩)
    exact (hcell_int j hj').trans
      (mul_le_mul_of_nonneg_right (optimalInput_real_refPartitionSet_le hn hj') hS_nn)
  have hsum_ub := sum_iSup_binomialKernel_refPartitionSet_le hn hy
  have hcap_exp : Real.exp (-binomialCapacity n) * √(n : ℝ) ≤ √(6 * Real.exp 1 / Real.pi) := by
    have h1 : Real.exp (-binomialCapacity n) ≤
        Real.exp (-((1 / 2 : ℝ) * Real.log ((n : ℝ) * Real.pi / (6 * Real.exp 1)))) :=
      Real.exp_le_exp.mpr (neg_le_neg (binomialCapacity_ge_half_log hn))
    have h2 : Real.exp (-((1 / 2 : ℝ) * Real.log ((n : ℝ) * Real.pi / (6 * Real.exp 1)))) =
        √(6 * Real.exp 1 / ((n : ℝ) * Real.pi)) := by
      have harg : -((1 / 2 : ℝ) * Real.log ((n : ℝ) * Real.pi / (6 * Real.exp 1))) =
          Real.log √(6 * Real.exp 1 / ((n : ℝ) * Real.pi)) := by
        have hl1 : Real.log ((n : ℝ) * Real.pi / (6 * Real.exp 1)) =
            Real.log ((n : ℝ) * Real.pi) - Real.log (6 * Real.exp 1) :=
          Real.log_div (mul_pos hn0 pi_pos).ne' (by positivity)
        have hl2 : Real.log (6 * Real.exp 1 / ((n : ℝ) * Real.pi)) =
            Real.log (6 * Real.exp 1) - Real.log ((n : ℝ) * Real.pi) :=
          Real.log_div (by positivity) (mul_pos hn0 pi_pos).ne'
        rw [Real.log_sqrt (by positivity [pi_pos]), hl1, hl2]
        ring
      rw [harg, Real.exp_log (Real.sqrt_pos.mpr (by positivity [pi_pos]))]
    have h3 : √(6 * Real.exp 1 / ((n : ℝ) * Real.pi)) * √(n : ℝ) =
        √(6 * Real.exp 1 / Real.pi) := by
      rw [← Real.sqrt_mul (by positivity [pi_pos])]
      congr 1; field_simp [hn0.ne', pi_ne_zero]
    nlinarith [Real.sqrt_nonneg (n : ℝ), h1, h2, h3]
  have hinv_eq : cStar⁻¹ =
      Real.exp (8 / 25) * √(6 * Real.exp 1 / Real.pi) * (5 * Real.pi / 2 + 6) := by
    rw [cStar_def, inv_div, div_eq_mul_inv, ← Real.exp_neg,
      show -(-8 / 25 : ℝ) = 8 / 25 by norm_num]; ring
  have hexp_split : Real.exp (8 / 25 - binomialCapacity n) =
      Real.exp (8 / 25) * Real.exp (-binomialCapacity n) := by
    rw [sub_eq_add_neg, Real.exp_add]
  have href_nn : 0 ≤ (refOutputMeasure n).real {y} := measureReal_nonneg
  have hprod1 : (optimalOutput n).real {y} ≤
      Real.exp (8 / 25) * (Real.exp (-binomialCapacity n) * √(n : ℝ)) *
        (5 * Real.pi / 2 + 6) * (refOutputMeasure n).real {y} := by
    calc (optimalOutput n).real {y}
        ≤ Real.exp (8 / 25 - binomialCapacity n) * ∑ j ∈ Finset.range N, S j := hmass_sum
      _ ≤ Real.exp (8 / 25 - binomialCapacity n) *
            ((5 * Real.pi / 2 + 6) * √(n : ℝ) * (refOutputMeasure n).real {y}) :=
          mul_le_mul_of_nonneg_left hsum_ub (Real.exp_pos _).le
      _ = Real.exp (8 / 25) * (Real.exp (-binomialCapacity n) * √(n : ℝ)) *
            (5 * Real.pi / 2 + 6) * (refOutputMeasure n).real {y} := by
          rw [hexp_split]; ring
  refine hprod1.trans ?_
  rw [hinv_eq]
  have h5pi : 0 ≤ 5 * Real.pi / 2 + 6 := by positivity [pi_pos]
  have hstep1 : Real.exp (8 / 25) * (Real.exp (-binomialCapacity n) * √(n : ℝ)) *
      (5 * Real.pi / 2 + 6) ≤
      Real.exp (8 / 25) * √(6 * Real.exp 1 / Real.pi) * (5 * Real.pi / 2 + 6) :=
    mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hcap_exp (Real.exp_pos (8 / 25 : ℝ)).le) h5pi
  exact mul_le_mul_of_nonneg_right hstep1 href_nn

/-- **Theorem (`\label{thm:optimal-output}`, Part 1b)**: for all `1 ≤ n` and `y ≤ n`,
$$c_\star \le \frac{P_{Y_r}(y)}{P_{Y^\star}(y)}.$$ -/
theorem cStar_le_refOutputMeasure_div_optimalOutput {n y : ℕ} (hn : 1 ≤ n) (hy : y ≤ n) :
    cStar ≤ (refOutputMeasure n).real {y} / (optimalOutput n).real {y} := by
  have hratio := optimalOutput_real_singleton_le_cStar_inv_mul_refOutputMeasure hn hy
  have hp_pos : 0 < (optimalOutput n).real {y} := optimalOutput_real_singleton_pos hy
  rw [le_div_iff₀ hp_pos]
  have hmul := mul_le_mul_of_nonneg_left hratio cStar_pos.le
  rwa [← mul_assoc, mul_inv_cancel₀ cStar_pos.ne', one_mul] at hmul

/-- **Theorem (`\label{thm:optimal-output}`, Part 2, Eq. `\label{eq:upper_gap}`)**:
for `1 ≤ n`, $D(P_{Y_r} \Vert P_{Y^\star}) \le \mathrm{Gap}(n)$, and for `444 ≤ n`,
$D(P_{Y_r} \Vert P_{Y^\star}) \le 17 / \log(n\pi / (2e))$. -/
theorem toReal_klDiv_refOutputMeasure_optimalOutput_le_seventeen {n : ℕ} (hn : 444 ≤ n) :
    (klDiv (refOutputMeasure n) (optimalOutput n)).toReal ≤
      17 / Real.log ((n : ℝ) * Real.pi / (2 * Real.exp 1)) :=
  (toReal_klDiv_refOutputMeasure_optimalOutput_le n).trans (capacityGap_le_seventeen_div_log hn)

end Papers.arxiv_2607_02683
