module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: SeungJu Lee, "The Hardy-Littlewood
   asymptotic for prime pairs of fixed even difference from a uniform zeta-ratios conjecture",
   arXiv:2610.32672, https://arxiv.org/abs/2610.32672. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2610_32672.MellinContour

import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ZetaBounds
import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ZetaGrowthBounds
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Vertical Mellin Convolution, Strip Decay, and Truncated Remainder (`§4.2`--`§4.3`)

Formalization of the vertical Mellin transform decay for `G(s)`, polynomial vertical growth of
`C(z)`, the vertical Mellin convolution identity for `\widetilde{W^2}(z)`, and truncated contour
remainder estimates from Sections 4.2 and 4.3 of SeungJu Lee, *The Hardy--Littlewood asymptotic for
prime pairs of fixed even difference from a uniform zeta-ratios conjecture* (`arXiv:2610.32672`).

## Main declarations

- `Papers.«arxiv-2610.32672».weightMellinG_one_eq_half_fourier_zero`: `G(1) = φ(0) / 2`.
- `Papers.«arxiv-2610.32672».norm_weightMellinG_le_inv`: vertical decay
  `‖G(s)‖ ≤ C * (1 + |Im s|)⁻¹` on closed vertical strips `a ≤ Re s ≤ b` with `-1 < a`.
- `Papers.«arxiv-2610.32672».norm_ratiosConstantFactor_le`: polynomial vertical bound for `C(z)` on
  `Re z = 2η`.
- `Papers.«arxiv-2610.32672».mellinTransform_sq_eq_vertical_conv`: vertical Mellin convolution
  identity for `\widetilde{W^2}(z)` on `Re z = 2η`.
- `Papers.«arxiv-2610.32672».contourRemainderQTrunc`,
  `Papers.«arxiv-2610.32672».norm_contourRemainderQ_sub_trunc_le`,
  `Papers.«arxiv-2610.32672».norm_sq_contourRemainderQTrunc_eq`: truncated remainder `Q_x^{≤K}`.

## Formalization notes

None.
-/

@[expose] public section

open Complex Real Filter Set Finset MeasureTheory Topology
open scoped ArithmeticFunction.vonMangoldt BigOperators Interval ComplexConjugate

namespace Papers.arxiv_2610_32672
/-! ### Admissible Even Schwartz Time Weights and Mellin Transform `G(s)` -/

/-- Analytic properties shared by `timeWeightPlus h` and `timeWeightMinus h`. -/
private def IsAdmissibleTimeWeight (g : ℝ → ℝ) : Prop :=
  ContDiff ℝ (⊤ : ℕ∞) g ∧
  (∀ t : ℝ, g (-t) = g t) ∧
  (∀ t : ℝ, 0 ≤ g t) ∧
  g 0 = 0 ∧
  (∃ C > 0, ∀ t : ℝ, |g t| ≤ C * t ^ 2) ∧
  (∃ C > 0, ∀ t : ℝ, |deriv g t| ≤ C * |t|) ∧
  (∀ N : ℕ, ∃ C > 0, ∀ t : ℝ, |t| ^ N * |g t| ≤ C) ∧
  (∀ N : ℕ, ∃ C > 0, ∀ t : ℝ, |t| ^ N * |deriv g t| ≤ C)

private lemma timeWeightPlus_isAdmissible (h : ℕ) :
    IsAdmissibleTimeWeight (timeWeightPlus h) :=
  ⟨timeWeightPlus_contDiff h, timeWeightPlus_even h, timeWeightPlus_nonneg h,
    timeWeightPlus_zero h, abs_timeWeightPlus_le_mul_sq h,
    abs_deriv_timeWeightPlus_le_mul_abs h, timeWeightPlus_rapid_decay h,
    deriv_timeWeightPlus_rapid_decay h⟩

private lemma timeWeightMinus_isAdmissible (h : ℕ) :
    IsAdmissibleTimeWeight (timeWeightMinus h) :=
  ⟨timeWeightMinus_contDiff h, timeWeightMinus_even h, timeWeightMinus_nonneg h,
    timeWeightMinus_zero h, abs_timeWeightMinus_le_mul_sq h,
    abs_deriv_timeWeightMinus_le_mul_abs h, timeWeightMinus_rapid_decay h,
    deriv_timeWeightMinus_rapid_decay h⟩

private lemma isAdmissible_either {h : ℕ} {g : ℝ → ℝ}
    (hg : g = timeWeightPlus h ∨ g = timeWeightMinus h) : IsAdmissibleTimeWeight g := by
  rcases hg with rfl | rfl
  · exact timeWeightPlus_isAdmissible h
  · exact timeWeightMinus_isAdmissible h

private lemma integrable_of_isAdmissible {g : ℝ → ℝ} (hg : IsAdmissibleTimeWeight g) :
    Integrable g := by
  obtain ⟨hcont, _, _, _, _, _, hdec, _⟩ := hg
  obtain ⟨C, hC, hb⟩ := hdec 2
  obtain ⟨M₀, hM₀⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    hcont.continuous.norm.continuousOn
  let M : ℝ := max (max M₀ C) 1
  refine (integrable_inv_one_add_sq.const_mul (M + C)).mono hcont.continuous.aestronglyMeasurable ?_
  filter_upwards with t
  have hpos : 0 < 1 + t ^ 2 := by positivity
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : 0 < M + C),
    abs_of_pos (inv_pos.mpr hpos), le_mul_inv_iff₀ hpos,
    show |g t| * (1 + t ^ 2) = |g t| + |t| ^ 2 * |g t| by rw [sq_abs]; ring]
  have hM : |g t| ≤ M := by
    by_cases ht : |t| ≤ 1
    · exact (by simpa [Real.norm_eq_abs] using hM₀ t (abs_le.mp ht) : |g t| ≤ M₀).trans
        ((le_max_left _ _).trans (le_max_left _ _))
    · push Not at ht; have : 1 ≤ |t| ^ 2 := by nlinarith
      exact ((by nlinarith [abs_nonneg (g t)] : |g t| ≤ |t| ^ 2 * |g t|).trans (hb t)).trans
        ((le_max_right _ _).trans (le_max_left _ _))
  linarith [hb t]

private lemma integral_Ioi_even_eq_half {g : ℝ → ℝ} (hg_int : Integrable g)
    (hg_even : ∀ t : ℝ, g (-t) = g t) :
    ∫ t in Set.Ioi (0 : ℝ), g t = (1 / 2 : ℝ) * ∫ t : ℝ, g t := by
  have h_split : (∫ t in Set.Iic (0 : ℝ), g t) + ∫ t in Set.Ioi (0 : ℝ), g t = ∫ t : ℝ, g t := by
    simpa [Set.compl_Iic] using integral_add_compl measurableSet_Iic hg_int
  have h_ic : ∫ t in Set.Iic (0 : ℝ), g t = ∫ t in Set.Ici (0 : ℝ), g t := by
    rw [← integral_indicator measurableSet_Iic, ← integral_indicator measurableSet_Ici,
      ← integral_neg_eq_self ((Set.Iic (0 : ℝ)).indicator g) volume]
    congr 1 with t
    by_cases ht : 0 ≤ t
    · rw [Set.indicator_of_mem (show -t ∈ Set.Iic (0 : ℝ) by simp; linarith),
        Set.indicator_of_mem (show t ∈ Set.Ici (0 : ℝ) by simp; linarith), hg_even]
    · rw [Set.indicator_of_notMem (show -t ∉ Set.Iic (0 : ℝ) by simp; linarith),
        Set.indicator_of_notMem (show t ∉ Set.Ici (0 : ℝ) by simp; linarith)]
  rw [h_ic, integral_Ici_eq_integral_Ioi] at h_split; linarith

/-- Equality `G(1) = φ(0) / 2` in Section 4.3 (`(4.18)`). -/
theorem weightMellinG_one_eq_half_fourier_zero {h : ℕ} {g : ℝ → ℝ}
    (hg : g = timeWeightPlus h ∨ g = timeWeightMinus h) :
    weightMellinG g 1 = (1 / 2 : ℂ) * fourierTransform (fun u ↦ (g u : ℂ)) 0 := by
  have hadm := isAdmissible_either hg
  rw [weightMellinG_def, mellinTransform_def, fourierTransform_def]
  have h1 : (∫ u in Set.Ioi (0 : ℝ), (g u : ℂ) * (u : ℂ) ^ ((1 : ℂ) - 1)) =
      ((∫ u in Set.Ioi (0 : ℝ), g u : ℝ) : ℂ) := by
    have hfun : (fun u : ℝ ↦ (g u : ℂ) * (u : ℂ) ^ ((1 : ℂ) - 1)) = fun u : ℝ ↦ (g u : ℂ) := by
      ext u; simp
    rw [hfun]
    exact Complex.ofRealCLM.integral_comp_comm ((integrable_of_isAdmissible hadm).integrableOn)
  have h2 : (∫ t : ℝ, (g t : ℂ) *
      Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * ((0 : ℝ) : ℂ) * (t : ℂ))) =
      ((∫ t : ℝ, g t : ℝ) : ℂ) := by
    have hfun : (fun t : ℝ ↦ (g t : ℂ) *
        Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * ((0 : ℝ) : ℂ) * (t : ℂ))) =
        fun t : ℝ ↦ (g t : ℂ) := by
      ext t; simp
    rw [hfun]
    exact Complex.ofRealCLM.integral_comp_comm (integrable_of_isAdmissible hadm)
  rw [h1, h2, integral_Ioi_even_eq_half (integrable_of_isAdmissible hadm) hadm.2.1]
  push_cast; ring

private lemma integrableOn_Ioi_mellin_of_zero_bound {f : ℝ → ℝ} (hf_cont : Continuous f)
    {p : ℝ} (hp : 0 ≤ p) (hf0 : ∃ C₀ > 0, ∀ v : ℝ, v ∈ Set.Ioc (0 : ℝ) 1 → |f v| ≤ C₀ * v ^ p)
    (hf_inf : ∀ N : ℕ, ∃ C > 0, ∀ v : ℝ, |v| ^ N * |f v| ≤ C)
    {a b : ℝ} (ha : -p < a) :
    ∃ C > 0, ∀ s : ℂ, a ≤ s.re → s.re ≤ b →
      IntegrableOn (fun v : ℝ ↦ (f v : ℂ) * (v : ℂ) ^ (s - 1)) (Set.Ioi 0) ∧
      ∫ v in Set.Ioi (0 : ℝ), ‖(f v : ℂ) * (v : ℂ) ^ (s - 1)‖ ≤ C := by
  have _ := hp
  obtain ⟨C₀, hC₀, hb₀⟩ := hf0
  let N : ℕ := Nat.ceil (max b 0) + 3
  obtain ⟨CN, hCN, hbN⟩ := hf_inf N
  have hmaj0 : IntegrableOn (fun v : ℝ ↦ C₀ * v ^ (a + p - 1)) (Set.Ioc 0 1) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
      ((intervalIntegral.intervalIntegrable_rpow'
        (by linarith : (-1 : ℝ) < a + p - 1)).const_mul C₀)
  have hmaj1 : IntegrableOn (fun v : ℝ ↦ CN * v ^ (b - 1 - (N : ℝ))) (Set.Ioi 1) :=
    (integrableOn_Ioi_rpow_of_lt (by
      have : b ≤ (Nat.ceil (max b 0) : ℝ) := (le_max_left b 0).trans (Nat.le_ceil _)
      dsimp only [N]; push_cast; linarith) zero_lt_one).const_mul CN
  let C : ℝ := (∫ v in Set.Ioc (0 : ℝ) 1, C₀ * v ^ (a + p - 1)) +
    (∫ v in Set.Ioi (1 : ℝ), CN * v ^ (b - 1 - (N : ℝ))) + 1
  have hint_pos : 0 < C := by
    have h1 : 0 ≤ ∫ v in Set.Ioc (0 : ℝ) 1, C₀ * v ^ (a + p - 1) :=
      MeasureTheory.setIntegral_nonneg measurableSet_Ioc fun v hv ↦
        mul_nonneg hC₀.le (Real.rpow_nonneg (le_of_lt hv.1) (a + p - 1))
    have h2 : 0 ≤ ∫ v in Set.Ioi (1 : ℝ), CN * v ^ (b - 1 - (N : ℝ)) :=
      MeasureTheory.setIntegral_nonneg measurableSet_Ioi fun v hv ↦
        mul_nonneg hCN.le (Real.rpow_nonneg (zero_lt_one.trans hv).le (b - 1 - (N : ℝ)))
    dsimp only [C]; linarith
  refine ⟨C, hint_pos, fun s hsa hsb ↦ ?_⟩
  have haes : AEStronglyMeasurable
      (fun v : ℝ ↦ (f v : ℂ) * (v : ℂ) ^ (s - 1)) (volume.restrict (Set.Ioi 0)) := by
    refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
    refine (Complex.continuous_ofReal.comp hf_cont).continuousOn.mul ?_
    refine ContinuousOn.cpow_const continuous_ofReal.continuousOn fun v hv ↦ ?_
    exact Or.inl (by simp only [ofReal_re]; exact Set.mem_Ioi.mp hv)
  have hdom0 : ∀ v ∈ Set.Ioc (0 : ℝ) 1,
      ‖(f v : ℂ) * (v : ℂ) ^ (s - 1)‖ ≤ C₀ * v ^ (a + p - 1) := by
    intro v hv
    rw [norm_mul, Complex.norm_real, Complex.norm_cpow_eq_rpow_re_of_pos hv.1, sub_re, one_re]
    have hfv := hb₀ v hv
    have hpow : v ^ (s.re - 1) ≤ v ^ (a - 1) :=
      Real.rpow_le_rpow_of_exponent_ge hv.1 hv.2 (by linarith)
    calc |f v| * v ^ (s.re - 1) ≤ (C₀ * v ^ p) * v ^ (a - 1) :=
          mul_le_mul hfv hpow (Real.rpow_nonneg hv.1.le _)
            (mul_nonneg hC₀.le (Real.rpow_nonneg hv.1.le _))
      _ = C₀ * (v ^ p * v ^ (a - 1)) := by ring
      _ = C₀ * v ^ (a + p - 1) := by
          rw [← Real.rpow_add hv.1]; congr 1; ring_nf
  have hdom1 : ∀ v ∈ Set.Ioi (1 : ℝ),
      ‖(f v : ℂ) * (v : ℂ) ^ (s - 1)‖ ≤ CN * v ^ (b - 1 - (N : ℝ)) := by
    intro v hv; have hv_pos : 0 < v := zero_lt_one.trans hv
    rw [norm_mul, Complex.norm_real, Complex.norm_cpow_eq_rpow_re_of_pos hv_pos, sub_re, one_re]
    have hfv : |f v| ≤ CN * v ^ (-(N : ℝ)) := by
      have h1 := hbN v; rw [abs_of_pos hv_pos] at h1
      rw [Real.rpow_neg hv_pos.le, Real.rpow_natCast, ← div_eq_mul_inv,
        le_div_iff₀ (pow_pos hv_pos N), mul_comm]
      exact h1
    have hpow : v ^ (s.re - 1) ≤ v ^ (b - 1) :=
      Real.rpow_le_rpow_of_exponent_le hv.le (by linarith)
    calc |f v| * v ^ (s.re - 1) ≤ (CN * v ^ (-(N : ℝ))) * v ^ (b - 1) :=
          mul_le_mul hfv hpow (Real.rpow_nonneg hv_pos.le _)
            (mul_nonneg hCN.le (Real.rpow_nonneg hv_pos.le _))
      _ = CN * (v ^ (-(N : ℝ)) * v ^ (b - 1)) := by ring
      _ = CN * v ^ (b - 1 - (N : ℝ)) := by
          rw [← Real.rpow_add hv_pos]; congr 1; ring_nf
  have hint0 : IntegrableOn (fun v : ℝ ↦ (f v : ℂ) * (v : ℂ) ^ (s - 1)) (Set.Ioc 0 1) :=
    hmaj0.mono' (haes.mono_set Set.Ioc_subset_Ioi_self)
      ((ae_restrict_mem measurableSet_Ioc).mono fun v hv ↦ hdom0 v hv)
  have hint1 : IntegrableOn (fun v : ℝ ↦ (f v : ℂ) * (v : ℂ) ^ (s - 1)) (Set.Ioi 1) :=
    hmaj1.mono' (haes.mono_set (Set.Ioi_subset_Ioi zero_le_one))
      ((ae_restrict_mem measurableSet_Ioi).mono fun v hv ↦ hdom1 v hv)
  have hunion : Set.Ioc (0 : ℝ) 1 ∪ Set.Ioi 1 = Set.Ioi 0 := Set.Ioc_union_Ioi_eq_Ioi zero_le_one
  have hint_all : IntegrableOn (fun v : ℝ ↦ (f v : ℂ) * (v : ℂ) ^ (s - 1)) (Set.Ioi 0) :=
    hunion ▸ hint0.union hint1
  refine ⟨hint_all, ?_⟩
  rw [← hunion]
  have hnorm_u := MeasureTheory.setIntegral_union (Set.Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
    hint0.norm hint1.norm
  rw [hnorm_u]
  have h1 := MeasureTheory.setIntegral_mono_on hint0.norm hmaj0 measurableSet_Ioc hdom0
  have h2 := MeasureTheory.setIntegral_mono_on hint1.norm hmaj1 measurableSet_Ioi hdom1
  dsimp only [C]; linarith

private lemma weightMellinG_ibp_once {g : ℝ → ℝ} (hg : IsAdmissibleTimeWeight g)
    {s : ℂ} (hs : -1 < s.re) :
    s * weightMellinG g s = -mellinTransform (fun v ↦ ((deriv g v : ℝ) : ℂ)) (s + 1) := by
  obtain ⟨hcont, _, _, _, ⟨C₀, hC₀, hb₀⟩, ⟨C₁, hC₁, hb₁⟩, hdec, hdecd⟩ := hg
  have hdg_cont : Continuous (deriv g) := hcont.continuous_deriv (by simp)
  have hb₀_rpow : ∃ C > 0, ∀ v ∈ Set.Ioc (0 : ℝ) 1, |g v| ≤ C * v ^ (2 : ℝ) :=
    ⟨C₀, hC₀, fun v _ ↦ by simpa using hb₀ v⟩
  have hb₁_rpow : ∃ C > 0, ∀ v ∈ Set.Ioc (0 : ℝ) 1, |deriv g v| ≤ C * v ^ (1 : ℝ) :=
    ⟨C₁, hC₁, fun v hv ↦ by simpa [abs_of_pos hv.1] using hb₁ v⟩
  obtain ⟨_, _, hint_g⟩ := integrableOn_Ioi_mellin_of_zero_bound hcont.continuous (p := 2)
    (by norm_num) hb₀_rpow hdec (a := s.re) (b := s.re) (by linarith)
  obtain ⟨_, _, hint_dg⟩ := integrableOn_Ioi_mellin_of_zero_bound hdg_cont (p := 1)
    (by norm_num) hb₁_rpow hdecd (a := (s + 1).re) (b := (s + 1).re) (by simp; linarith)
  have hu : ∀ v ∈ Set.Ioi (0 : ℝ),
      HasDerivAt (fun x : ℝ ↦ (g x : ℂ)) ((deriv g v : ℝ) : ℂ) v := fun v _ ↦
    ((hcont.differentiable (by simp)).differentiableAt.hasDerivAt).ofReal_comp
  have hv : ∀ v ∈ Set.Ioi (0 : ℝ),
      HasDerivAt (fun x : ℝ ↦ (x : ℂ) ^ s) (s * (v : ℂ) ^ (s - 1)) v := by
    intro v hv_pos
    have h1 : HasDerivAt (fun z : ℂ ↦ z ^ s) (s * (v : ℂ) ^ (s - 1)) (v : ℂ) :=
      (Complex.hasStrictDerivAt_cpow_const (c := s)
        (Or.inl (by simp only [ofReal_re]; exact Set.mem_Ioi.mp hv_pos))).hasDerivAt
    exact h1.comp_ofReal
  have huv' : IntegrableOn (fun v : ℝ ↦ (g v : ℂ) * (s * (v : ℂ) ^ (s - 1))) (Set.Ioi 0) :=
    Integrable.congr ((hint_g s le_rfl le_rfl).1.const_mul s)
      (Filter.Eventually.of_forall fun v ↦ by ring)
  have hu'v : IntegrableOn (fun v : ℝ ↦ ((deriv g v : ℝ) : ℂ) * (v : ℂ) ^ s) (Set.Ioi 0) := by
    simpa [add_sub_cancel_right] using (hint_dg (s + 1) le_rfl le_rfl).1
  have hzero : Tendsto (fun v : ℝ ↦ (g v : ℂ) * (v : ℂ) ^ s) (𝓝[>] 0) (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero_norm' ?_
      (((continuous_rpow_const (by linarith : (0 : ℝ) ≤ s.re + 2)).continuousAt.tendsto.mono_left
        nhdsWithin_le_nhds).const_mul C₀ |>.trans_eq (by
          rw [zero_rpow (by linarith : s.re + 2 ≠ 0), mul_zero]))
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with v hv
    rw [norm_mul, Complex.norm_real, Complex.norm_cpow_eq_rpow_re_of_pos hv.1,
      Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (Real.rpow_nonneg hv.1.le _))]
    calc |g v| * v ^ s.re ≤ (C₀ * v ^ 2) * v ^ s.re :=
          mul_le_mul_of_nonneg_right (hb₀ v) (Real.rpow_nonneg hv.1.le _)
      _ = C₀ * (v ^ (2 : ℝ) * v ^ s.re) := by rw [Real.rpow_two]; ring
      _ = C₀ * v ^ (s.re + 2) := by
          rw [← Real.rpow_add hv.1, add_comm]
  have hinf : Tendsto (fun v : ℝ ↦ (g v : ℂ) * (v : ℂ) ^ s) atTop (𝓝 0) := by
    let N : ℕ := Nat.ceil (max s.re 0) + 2
    obtain ⟨CN, hCN, hbN⟩ := hdec N
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero_norm' ?_
      ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1)).const_mul CN |>.trans_eq
        (by rw [mul_zero]))
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with v hv
    have hv_pos : 0 < v := zero_lt_one.trans hv
    rw [norm_mul, Complex.norm_real, Complex.norm_cpow_eq_rpow_re_of_pos hv_pos,
      Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (Real.rpow_nonneg hv_pos.le _))]
    have hfv : |g v| ≤ CN * v ^ (-(N : ℝ)) := by
      have h1 := hbN v; rw [abs_of_pos hv_pos] at h1
      rw [Real.rpow_neg hv_pos.le, Real.rpow_natCast, ← div_eq_mul_inv,
        le_div_iff₀ (pow_pos hv_pos N), mul_comm]
      exact h1
    have hexp : s.re - (N : ℝ) ≤ -1 := by
      have : s.re ≤ (Nat.ceil (max s.re 0) : ℝ) := (le_max_left s.re 0).trans (Nat.le_ceil _)
      dsimp only [N]; push_cast; linarith
    calc |g v| * v ^ s.re ≤ (CN * v ^ (-(N : ℝ))) * v ^ s.re :=
          mul_le_mul_of_nonneg_right hfv (Real.rpow_nonneg hv_pos.le _)
      _ = CN * (v ^ (-(N : ℝ)) * v ^ s.re) := by ring
      _ = CN * v ^ (s.re - (N : ℝ)) := by rw [← Real.rpow_add hv_pos]; congr 1; ring_nf
      _ ≤ CN * v ^ (-1 : ℝ) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hv.le hexp) hCN.le
  have hibp := MeasureTheory.integral_Ioi_mul_deriv_eq_deriv_mul hu hv huv' hu'v hzero hinf
  simp only [sub_self, zero_sub] at hibp
  rw [weightMellinG_def, mellinTransform_def, mellinTransform_def, add_sub_cancel_right,
    ← MeasureTheory.integral_const_mul]
  have hrew : (∫ v in Set.Ioi (0 : ℝ), s * ((g v : ℂ) * (v : ℂ) ^ (s - 1))) =
      ∫ v in Set.Ioi (0 : ℝ), (g v : ℂ) * (s * (v : ℂ) ^ (s - 1)) := by
    congr 1 with v; ring
  rw [hrew, hibp]

/-- Vertical decay `‖G(s)‖ ≤ C * (1 + |Im s|)⁻¹` on any closed strip `a ≤ Re s ≤ b` with
`-1 < a` (`§4.2`). -/
theorem norm_weightMellinG_le_inv {h : ℕ} {g : ℝ → ℝ}
    (hg : g = timeWeightPlus h ∨ g = timeWeightMinus h)
    {a b : ℝ} (ha : -1 < a) :
    ∃ C > 0, ∀ s : ℂ, a ≤ s.re → s.re ≤ b →
      ‖weightMellinG g s‖ ≤ C * (1 + |s.im|)⁻¹ := by
  obtain ⟨hcont, _, _, _, ⟨C₀, hC₀, hb₀⟩, ⟨C₁, hC₁, hb₁⟩, hdec, hdecd⟩ := isAdmissible_either hg
  obtain ⟨M₀, hM₀, hbd₀⟩ := integrableOn_Ioi_mellin_of_zero_bound hcont.continuous (p := 2)
    (by norm_num) ⟨C₀, hC₀, fun v _ ↦ by simpa using hb₀ v⟩ hdec (a := a) (b := b) (by linarith)
  obtain ⟨M₁, hM₁, hbd₁⟩ := integrableOn_Ioi_mellin_of_zero_bound
    (hcont.continuous_deriv (by simp)) (p := 1) (by norm_num)
    ⟨C₁, hC₁, fun v hv ↦ by simpa [abs_of_pos hv.1] using hb₁ v⟩ hdecd
    (a := a + 1) (b := b + 1) (by linarith)
  refine ⟨M₀ + M₁, by positivity, fun s hsa hsb ↦ ?_⟩
  have hg_le : ‖weightMellinG g s‖ ≤ M₀ := by
    rw [weightMellinG_def, mellinTransform_def]
    exact (MeasureTheory.norm_integral_le_integral_norm _).trans (hbd₀ s hsa hsb).2
  have hdg_le : |s.im| * ‖weightMellinG g s‖ ≤ M₁ := by
    have hibp := congrArg norm
      (weightMellinG_ibp_once (isAdmissible_either hg) (by linarith : -1 < s.re))
    rw [norm_mul, norm_neg] at hibp
    have hdg_bd : ‖mellinTransform (fun v ↦ ((deriv g v : ℝ) : ℂ)) (s + 1)‖ ≤ M₁ := by
      rw [mellinTransform_def]
      exact (MeasureTheory.norm_integral_le_integral_norm _).trans
        (hbd₁ (s + 1) (by simp; linarith) (by simp; linarith)).2
    exact (mul_le_mul_of_nonneg_right (Complex.abs_im_le_norm s) (norm_nonneg _)).trans
      (hibp ▸ hdg_bd)
  have hpos : 0 < 1 + |s.im| := by linarith [abs_nonneg s.im]
  rw [← div_eq_mul_inv, le_div_iff₀ hpos, mul_comm, add_mul, one_mul]
  linarith

/-! ### Polynomial Vertical Bound for `C(z)` and Mellin Convolution -/

/-- Polynomial vertical bound `‖C(z)‖ ≤ C * (1 + |Im z|) ^ A` on `Re z = 2 * eta = 1 / 8`. -/
theorem norm_ratiosConstantFactor_le :
    ∃ C A : ℝ, 0 < C ∧ 0 ≤ A ∧ ∀ z : ℂ, z.re = 2 * eta →
      ‖ratiosConstantFactor z‖ ≤ C * (1 + |z.im|) ^ A := by
  obtain ⟨Cs, As, hCs, hAs, hstrip⟩ :=
    RiemannZeta.exists_norm_riemannZeta_le_on_strip (1 / 2) 1
  have hcomp : IsCompact (Set.Icc (-1 : ℝ) 1) := isCompact_Icc
  have hcont : ContinuousOn (fun y : ℝ ↦ riemannZeta ((7 / 8 : ℂ) - (y : ℂ) * Complex.I))
      (Set.Icc (-1 : ℝ) 1) := by
    intro y _
    have hne1 : (7 / 8 : ℂ) - (y : ℂ) * Complex.I ≠ 1 := fun h0 ↦ by
      have := congrArg Complex.re h0; simp at this; norm_num at this
    exact ((differentiableAt_riemannZeta hne1).continuousAt.comp
      (f := fun u : ℝ ↦ (7 / 8 : ℂ) - (u : ℂ) * Complex.I) (by fun_prop)).continuousWithinAt
  obtain ⟨M₀, hM₀⟩ := hcomp.exists_bound_of_continuousOn hcont
  let M_low : ℝ := max 1 M₀
  have hsum_p : Summable (fun p : Nat.Primes ↦ 16 * ((p : ℕ) : ℝ) ^ (-(9 / 8 : ℝ))) :=
    ((Real.summable_nat_rpow.mpr (by norm_num : (-(9 / 8 : ℝ)) < -1)).comp_injective
      Subtype.val_injective).mul_left 16
  let CA : ℝ := Real.exp (∑' p : Nat.Primes, 16 * ((p : ℕ) : ℝ) ^ (-(9 / 8 : ℝ)))
  refine ⟨9 * max Cs M_low * CA, As, by positivity, hAs, fun z hz ↦ ?_⟩
  have hz_eq : z.re = 1 / 8 := by rw [hz, eta_def]; norm_num
  have hz1_re : (1 + z).re = 9 / 8 := by simp [hz_eq]; norm_num
  have hzeta1 : ‖riemannZeta (1 + z)‖ ≤ 9 := by
    have := RiemannZeta.norm_riemannZeta_le_one_add_inv (by linarith : 1 < (1 + z).re)
    rw [hz1_re] at this; linarith
  have h1mz_re : (1 - z).re = 7 / 8 := by simp [hz_eq]; norm_num
  have h1mz_im : |(1 - z).im| = |z.im| := by simp
  have hzeta2 : ‖riemannZeta (1 - z)‖ ≤ max Cs M_low * (1 + |z.im|) ^ As := by
    by_cases him : 1 ≤ |z.im|
    · have hb := hstrip (1 - z) (by linarith) (by linarith) (by linarith)
      rw [h1mz_im] at hb
      exact hb.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
    · push Not at him
      have hz_form : 1 - z = (7 / 8 : ℂ) - (z.im : ℂ) * Complex.I := by
        apply Complex.ext <;> simp [h1mz_re]
      rw [hz_form]
      have h1 : 1 ≤ (1 + |z.im|) ^ As :=
        Real.one_le_rpow (by linarith [abs_nonneg z.im]) hAs
      calc ‖riemannZeta ((7 / 8 : ℂ) - (z.im : ℂ) * Complex.I)‖
          ≤ M₀ := hM₀ z.im (abs_le.mp him.le)
        _ ≤ M_low := le_max_right _ _
        _ ≤ max Cs M_low * 1 := by linarith [le_max_right Cs M_low]
        _ ≤ max Cs M_low * (1 + |z.im|) ^ As := by gcongr
  have hprod_le : ‖primePairEulerProduct z‖ ≤ CA := by
    rw [primePairEulerProduct_def]
    have hfac_bd : ∀ p : Nat.Primes,
        ‖primePairEulerFactor z p - 1‖ ≤ 16 * ((p : ℕ) : ℝ) ^ (-(9 / 8 : ℝ)) := by
      intro p
      rw [primePairEulerFactor_def, sub_sub_cancel_left, norm_neg, norm_div]
      have hp2 : (2 : ℝ) ≤ ((p : ℕ) : ℝ) := by exact_mod_cast p.prop.two_le
      have hp_pos : (0 : ℝ) < ((p : ℕ) : ℝ) := by linarith
      have hpz : ‖((p : ℕ) : ℂ) ^ (-z)‖ ≤ ((p : ℕ) : ℝ) ^ (-(1 / 8 : ℝ)) := by
        rw [show (((p : ℕ) : ℂ)) = (((p : ℕ) : ℝ) : ℂ) by simp,
          Complex.norm_cpow_eq_rpow_re_of_pos hp_pos, Complex.neg_re, hz_eq]
      have hnum : ‖(((p : ℕ) : ℂ) ^ (-z) - 1) ^ 2‖ ≤ 4 := by
        rw [norm_pow]
        have htri : ‖((p : ℕ) : ℂ) ^ (-z) - 1‖ ≤ 2 := by
          have h1 := norm_sub_le (((p : ℕ) : ℂ) ^ (-z)) 1
          have h2 : ((p : ℕ) : ℝ) ^ (-(1 / 8 : ℝ)) ≤ 1 :=
            Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by norm_num)
          simp only [norm_one] at h1; linarith
        nlinarith [norm_nonneg (((p : ℕ) : ℂ) ^ (-z) - 1)]
      have hden : (1 / 4 : ℝ) * ((p : ℕ) : ℝ) ^ (2 : ℝ) ≤ ‖(((p : ℕ) : ℂ) - 1) ^ 2‖ := by
        rw [norm_pow, show (((p : ℕ) : ℂ) - 1) = ((((p : ℕ) : ℝ) - 1 : ℝ) : ℂ) by push_cast; ring,
          Complex.norm_real, Real.norm_of_nonneg (by linarith), Real.rpow_two]
        nlinarith
      have hden_pos : 0 < ‖(((p : ℕ) : ℂ) - 1) ^ 2‖ := by
        have : (0 : ℝ) < (1 / 4 : ℝ) * ((p : ℕ) : ℝ) ^ (2 : ℝ) := by positivity
        linarith
      rw [div_le_iff₀ hden_pos]
      have hp_rpow1 : ((p : ℕ) : ℝ) ^ (-(9 / 8 : ℝ)) * ((p : ℕ) : ℝ) ^ (9 / 8 : ℝ) = 1 := by
        rw [← Real.rpow_add hp_pos]
        have hexp : -(9 / 8 : ℝ) + 9 / 8 = 0 := by norm_num
        rw [hexp, Real.rpow_zero]
      have hp_rpow2 : ((p : ℕ) : ℝ) ^ (9 / 8 : ℝ) ≤ ((p : ℕ) : ℝ) ^ (2 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
      calc ‖(((p : ℕ) : ℂ) ^ (-z) - 1) ^ 2‖ ≤ 4 := hnum
        _ = 4 * 1 := (mul_one 4).symm
        _ = 4 * (((p : ℕ) : ℝ) ^ (-(9 / 8 : ℝ)) * ((p : ℕ) : ℝ) ^ (9 / 8 : ℝ)) := by
              rw [hp_rpow1]
        _ = (16 * ((p : ℕ) : ℝ) ^ (-(9 / 8 : ℝ))) *
              ((1 / 4 : ℝ) * ((p : ℕ) : ℝ) ^ (9 / 8 : ℝ)) := by ring
        _ ≤ (16 * ((p : ℕ) : ℝ) ^ (-(9 / 8 : ℝ))) *
              ((1 / 4 : ℝ) * ((p : ℕ) : ℝ) ^ (2 : ℝ)) := by gcongr
        _ ≤ (16 * ((p : ℕ) : ℝ) ^ (-(9 / 8 : ℝ))) * ‖(((p : ℕ) : ℂ) - 1) ^ 2‖ := by gcongr
    have hmulti : Multipliable (fun p : Nat.Primes ↦ 1 + 16 * ((p : ℕ) : ℝ) ^ (-(9 / 8 : ℝ))) :=
      multipliable_one_add_of_summable hsum_p.norm
    have hmulti_c : Multipliable (fun p : Nat.Primes ↦ primePairEulerFactor z p) := by
      simpa using multipliable_one_add_of_summable
        (hsum_p.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hfac_bd)
    have hnorm_tprod : ‖∏' p : Nat.Primes, primePairEulerFactor z p‖ ≤
        ∏' p : Nat.Primes, (1 + 16 * ((p : ℕ) : ℝ) ^ (-(9 / 8 : ℝ))) := by
      refine le_of_tendsto_of_tendsto (hmulti_c.hasProd.norm) hmulti.hasProd
        (Filter.Eventually.of_forall fun S ↦ ?_)
      calc ‖∏ p ∈ S, primePairEulerFactor z p‖
          ≤ ∏ p ∈ S, ‖primePairEulerFactor z p‖ := norm_prod_le S _
        _ ≤ ∏ p ∈ S, (1 + 16 * ((p : ℕ) : ℝ) ^ (-(9 / 8 : ℝ))) := by
            gcongr with p _
            have h1 := norm_add_le (1 : ℂ) (primePairEulerFactor z p - 1)
            rw [add_sub_cancel, norm_one] at h1
            linarith [hfac_bd p]
    refine hnorm_tprod.trans ?_
    dsimp only [CA]
    refine le_of_tendsto' hmulti.hasProd fun S ↦ ?_
    calc ∏ p ∈ S, (1 + 16 * ((p : ℕ) : ℝ) ^ (-(9 / 8 : ℝ)))
        ≤ ∏ p ∈ S, Real.exp (16 * ((p : ℕ) : ℝ) ^ (-(9 / 8 : ℝ))) := by
          gcongr with p _
          linarith [Real.add_one_le_exp (16 * ((p : ℕ) : ℝ) ^ (-(9 / 8 : ℝ)))]
      _ = Real.exp (∑ p ∈ S, 16 * ((p : ℕ) : ℝ) ^ (-(9 / 8 : ℝ))) := (Real.exp_sum _ _).symm
      _ ≤ Real.exp (∑' p : Nat.Primes, 16 * ((p : ℕ) : ℝ) ^ (-(9 / 8 : ℝ))) :=
          Real.exp_le_exp.mpr (hsum_p.sum_le_tsum S fun _ _ ↦ by positivity)
  rw [ratiosConstantFactor_def, norm_mul, norm_mul]
  calc ‖riemannZeta (1 + z)‖ * ‖riemannZeta (1 - z)‖ * ‖primePairEulerProduct z‖
      ≤ 9 * (max Cs M_low * (1 + |z.im|) ^ As) * CA := by
        gcongr
    _ = 9 * max Cs M_low * CA * (1 + |z.im|) ^ As := by ring

/-- Mellin convolution identity
`(1 / (2π)) ∫_{ℝ} \widetilde{W}(η + i y) \widetilde{W}(z - (η + i y)) dy = \widetilde{W^2}(z)`
for `Re z = 2 * eta` (`§4.3`). -/
theorem mellinTransform_sq_eq_vertical_conv {h : ℕ} (hh : 1 ≤ h) {W : ℝ → ℝ}
    (hW : IsSmoothCompactWeight h W) {z : ℂ} (hz : z.re = 2 * eta) :
    mellinTransform (fun u ↦ ((W u ^ 2 : ℝ) : ℂ)) z =
      (1 / (2 * (Real.pi : ℂ))) *
        ∫ y : ℝ,
          mellinTransform (fun u ↦ (W u : ℂ)) ((eta : ℂ) + (y : ℂ) * Complex.I) *
          mellinTransform (fun u ↦ (W u : ℂ)) (z - ((eta : ℂ) + (y : ℂ) * Complex.I)) := by
  have hkappa2 : kappa h < 2 := by
    rw [kappa_def]
    have hh1 : (1 : ℝ) ≤ (h : ℝ) := Nat.one_le_cast.mpr hh
    have : 1 / (25 * (h : ℝ)) ≤ 1 / 25 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    linarith
  have hW_int : ∀ s : ℂ, mellinTransform (fun u ↦ (W u : ℂ)) s =
      ∫ u in Set.Ioc (1 : ℝ) 2, (W u : ℂ) * (u : ℂ) ^ (s - 1) := by
    intro s
    rw [mellinTransform_def, ← MeasureTheory.integral_indicator measurableSet_Ioi,
      ← MeasureTheory.integral_indicator measurableSet_Ioc]
    congr 1; ext u
    by_cases hu : u ∈ Set.Ioc (1 : ℝ) 2
    · rw [Set.indicator_of_mem (Set.mem_Ioi.mpr (by linarith [hu.1])), Set.indicator_of_mem hu]
    · rw [Set.indicator_of_notMem hu]
      have hnot : u ∉ tsupport W := fun hm ↦ by
        have hioo := hW.2.2 hm
        exact hu ⟨hioo.1, hioo.2.le.trans hkappa2.le⟩
      simp [notMem_tsupport_iff_eventuallyEq.mp hnot |>.eq_of_nhds]
  have hW2_int : mellinTransform (fun u ↦ ((W u ^ 2 : ℝ) : ℂ)) z =
      ∫ u in Set.Ioc (1 : ℝ) 2, ((W u ^ 2 : ℝ) : ℂ) * (u : ℂ) ^ (z - 1) := by
    rw [mellinTransform_def, ← MeasureTheory.integral_indicator measurableSet_Ioi,
      ← MeasureTheory.integral_indicator measurableSet_Ioc]
    congr 1; ext u
    by_cases hu : u ∈ Set.Ioc (1 : ℝ) 2
    · rw [Set.indicator_of_mem (Set.mem_Ioi.mpr (by linarith [hu.1])), Set.indicator_of_mem hu]
    · rw [Set.indicator_of_notMem hu]
      have hnot : u ∉ tsupport W := fun hm ↦ by
        have hioo := hW.2.2 hm
        exact hu ⟨hioo.1, hioo.2.le.trans hkappa2.le⟩
      simp [notMem_tsupport_iff_eventuallyEq.mp hnot |>.eq_of_nhds]
  obtain ⟨C₁, hC₁, hdec₁⟩ := mellinTransform_smoothCompact_rpow_decay hh hW eta eta 2
  obtain ⟨MW, hMW⟩ := (isCompact_Icc (a := (1 : ℝ)) (b := 2)).exists_bound_of_continuousOn
    hW.1.continuous.norm.continuousOn
  let μ_u : Measure ℝ := volume.restrict (Set.Ioc 1 2)
  have hμ_fin : IsFiniteMeasure μ_u := ⟨by simp [μ_u, Real.volume_Ioc]⟩
  let F : ℝ → ℝ → ℂ := fun y u ↦
    mellinTransform (fun v ↦ (W v : ℂ)) ((eta : ℂ) + (y : ℂ) * Complex.I) *
      ((W u : ℂ) * (u : ℂ) ^ (z - ((eta : ℂ) + (y : ℂ) * Complex.I) - 1))
  let F_meas : ℝ × ℝ → ℂ := fun p ↦
    if 0 < p.2 then
      mellinTransform (fun v ↦ (W v : ℂ)) ((eta : ℂ) + (p.1 : ℂ) * Complex.I) *
        ((W p.2 : ℂ) * Complex.exp (Complex.log (p.2 : ℂ) *
          (z - ((eta : ℂ) + (p.1 : ℂ) * Complex.I) - 1)))
    else 0
  have hF_meas_fn : Measurable F_meas := by
    refine Measurable.ite (measurableSet_lt measurable_const measurable_snd) ?_ measurable_const
    refine (((mellinTransform_smoothCompact_differentiable hh hW).continuous.comp
      (by fun_prop : Continuous fun p : ℝ × ℝ ↦
        (eta : ℂ) + (p.1 : ℂ) * Complex.I)).measurable).mul ?_
    refine ((Complex.continuous_ofReal.comp
      (hW.1.continuous.comp continuous_snd)).measurable).mul ?_
    exact (((Complex.continuous_ofReal.comp continuous_snd).measurable.clog).mul
      ((by fun_prop : Continuous fun p : ℝ × ℝ ↦
        z - ((eta : ℂ) + (p.1 : ℂ) * Complex.I) - 1).measurable)).cexp
  have hF_ae_eq : Function.uncurry F =ᵐ[volume.prod μ_u] F_meas := by
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae
      (ae_restrict_mem measurableSet_Ioc)] with p hp
    have hu_pos : 0 < p.2 := zero_lt_one.trans hp.1
    have hu_ne : (p.2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hu_pos.ne'
    rw [Function.uncurry_def]; dsimp only [F, F_meas]
    rw [ite_eq_left_iff.mpr (fun hle ↦ absurd hu_pos hle), Complex.cpow_def_of_ne_zero hu_ne]
  have hF_meas : AEStronglyMeasurable (Function.uncurry F) (volume.prod μ_u) :=
    hF_meas_fn.aestronglyMeasurable.congr hF_ae_eq.symm
  let C_maj : ℝ := 2 * C₁ * max MW 1
  have hmaj_int : Integrable (fun p : ℝ × ℝ ↦ C_maj * (1 + p.1 ^ 2)⁻¹) (volume.prod μ_u) :=
    (integrable_inv_one_add_sq.const_mul C_maj).comp_fst μ_u
  have hF_int : Integrable (Function.uncurry F) (volume.prod μ_u) := by
    refine hmaj_int.mono hF_meas ?_
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae
      (ae_restrict_mem measurableSet_Ioc)] with p hp
    have hu_pos : 0 < p.2 := zero_lt_one.trans hp.1
    have hu_mem : p.2 ∈ Set.Icc (1 : ℝ) 2 := ⟨hp.1.le, hp.2⟩
    simp only [Function.uncurry_def, F,
      Real.norm_of_nonneg (by positivity : 0 ≤ C_maj * (1 + p.1 ^ 2)⁻¹)]
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_cpow_eq_rpow_re_of_pos hu_pos]
    have h1 := hdec₁ ((eta : ℂ) + (p.1 : ℂ) * Complex.I) (by simp) (by simp)
    have him : ((eta : ℂ) + (p.1 : ℂ) * Complex.I).im = p.1 := by simp
    rw [him] at h1
    have hsq : (1 + p.1 ^ 2) * (1 + |p.1|) ^ (-2 : ℝ) ≤ 2 := by
      rw [Real.rpow_neg (by linarith [abs_nonneg p.1]), Real.rpow_two, ← div_eq_mul_inv,
        div_le_iff₀ (by positivity)]
      nlinarith [abs_nonneg p.1, sq_abs p.1]
    have hm1 : ‖mellinTransform (fun v ↦ (W v : ℂ)) ((eta : ℂ) + (p.1 : ℂ) * Complex.I)‖ ≤
        (2 * C₁) * (1 + p.1 ^ 2)⁻¹ := by
      rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
      calc ‖mellinTransform (fun v ↦ (W v : ℂ)) ((eta : ℂ) + (p.1 : ℂ) * Complex.I)‖ *
            (1 + p.1 ^ 2)
          ≤ (C₁ * (1 + |p.1|) ^ (-2 : ℝ)) * (1 + p.1 ^ 2) := by gcongr
        _ = C₁ * ((1 + p.1 ^ 2) * (1 + |p.1|) ^ (-2 : ℝ)) := by ring
        _ ≤ C₁ * 2 := by gcongr
        _ = 2 * C₁ := by ring
    have hm2 : ‖W p.2‖ ≤ max MW 1 :=
      (by simpa using hMW p.2 hu_mem : ‖W p.2‖ ≤ MW).trans (le_max_left _ _)
    have hre : (z - ((eta : ℂ) + (p.1 : ℂ) * Complex.I) - 1).re = eta - 1 := by
      simp [hz]; ring
    rw [hre]
    have hm3 : p.2 ^ (eta - 1) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hp.1.le (by rw [eta_def]; norm_num)
    calc ‖mellinTransform (fun v ↦ (W v : ℂ)) ((eta : ℂ) + (p.1 : ℂ) * Complex.I)‖ *
          (‖W p.2‖ * p.2 ^ (eta - 1))
        ≤ ((2 * C₁) * (1 + p.1 ^ 2)⁻¹) * (max MW 1 * 1) := by
          refine mul_le_mul hm1 (mul_le_mul hm2 hm3 (Real.rpow_nonneg hu_pos.le _) (by positivity))
            (by positivity) (by positivity)
      _ = C_maj * (1 + p.1 ^ 2)⁻¹ := by dsimp only [C_maj]; ring
  have hswap := MeasureTheory.integral_integral_swap hF_int
  have hLHS : (∫ y : ℝ, ∫ u in Set.Ioc (1 : ℝ) 2, F y u) =
      ∫ y : ℝ,
        mellinTransform (fun u ↦ (W u : ℂ)) ((eta : ℂ) + (y : ℂ) * Complex.I) *
        mellinTransform (fun u ↦ (W u : ℂ)) (z - ((eta : ℂ) + (y : ℂ) * Complex.I)) := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
    dsimp only [F]
    rw [MeasureTheory.integral_const_mul, hW_int (z - ((eta : ℂ) + (y : ℂ) * Complex.I))]
  have hRHS : (1 / (2 * (Real.pi : ℂ))) *
      (∫ u in Set.Ioc (1 : ℝ) 2, ∫ y : ℝ, F y u) =
      mellinTransform (fun u ↦ ((W u ^ 2 : ℝ) : ℂ)) z := by
    rw [hW2_int, ← MeasureTheory.integral_const_mul]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun u hu ↦ ?_
    have hu_pos : 0 < u := zero_lt_one.trans hu.1
    have hu_ne : (u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hu_pos.ne'
    have hsplit : ∀ y : ℝ, F y u =
        ((W u : ℂ) * (u : ℂ) ^ (z - 1)) *
        ((u : ℂ) ^ (-((eta : ℂ) + (y : ℂ) * Complex.I)) *
          mellinTransform (fun v ↦ (W v : ℂ)) ((eta : ℂ) + (y : ℂ) * Complex.I)) := by
      intro y
      dsimp only [F]
      have hpow : (u : ℂ) ^ (z - ((eta : ℂ) + (y : ℂ) * Complex.I) - 1) =
          (u : ℂ) ^ (z - 1) * (u : ℂ) ^ (-((eta : ℂ) + (y : ℂ) * Complex.I)) := by
        rw [← Complex.cpow_add _ _ hu_ne]
        congr 1; ring
      rw [hpow]; ring
    simp_rw [hsplit]
    rw [MeasureTheory.integral_const_mul]
    have hinv := mellinTransform_smoothCompact_inversion hh hW eta u hu_pos
    calc (1 / (2 * (Real.pi : ℂ))) * (((W u : ℂ) * (u : ℂ) ^ (z - 1)) *
          ∫ y : ℝ, (u : ℂ) ^ (-((eta : ℂ) + (y : ℂ) * Complex.I)) *
            mellinTransform (fun v ↦ (W v : ℂ)) ((eta : ℂ) + (y : ℂ) * Complex.I))
        = ((W u : ℂ) * (u : ℂ) ^ (z - 1)) *
            ((1 / (2 * (Real.pi : ℂ))) *
              ∫ y : ℝ, (u : ℂ) ^ (-((eta : ℂ) + (y : ℂ) * Complex.I)) *
                mellinTransform (fun v ↦ (W v : ℂ)) ((eta : ℂ) + (y : ℂ) * Complex.I)) := by
            ring
      _ = ((W u : ℂ) * (u : ℂ) ^ (z - 1)) * (W u : ℂ) := by rw [hinv]
      _ = ((W u ^ 2 : ℝ) : ℂ) * (u : ℂ) ^ (z - 1) := by push_cast; ring
  rw [← hRHS, ← hswap, hLHS]

/-! ### `Proposition \ref{prop:moment-formula}` (`(4.10)`) -/

/-- Positive dilation change of variables on `Set.Ioi 0`. -/
theorem integral_Ioi_comp_mul_left {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ → E) {T : ℝ} (hT : 0 < T) :
    ∫ t in Set.Ioi (0 : ℝ), f t = T • ∫ u in Set.Ioi (0 : ℝ), f (T * u) := by
  rw [← MeasureTheory.integral_indicator measurableSet_Ioi,
    ← MeasureTheory.integral_indicator measurableSet_Ioi]
  have h := Measure.integral_comp_mul_left ((Set.Ioi (0 : ℝ)).indicator f) T
  rw [abs_of_pos (inv_pos.mpr hT)] at h
  have hsub : (fun u : ℝ ↦ (Set.Ioi (0 : ℝ)).indicator f (T * u)) =
      (Set.Ioi (0 : ℝ)).indicator (fun u : ℝ ↦ f (T * u)) := by
    ext u
    by_cases hu : 0 < u
    · rw [Set.indicator_of_mem (Set.mem_Ioi.mpr (mul_pos hT hu)),
        Set.indicator_of_mem (Set.mem_Ioi.mpr hu)]
    · rw [Set.indicator_of_notMem (Set.mem_Ioi.not.mpr (not_lt.mpr (mul_nonpos_of_nonneg_of_nonpos
        hT.le (not_lt.mp hu)))), Set.indicator_of_notMem hu]
  rw [hsub] at h
  have hinv : T • (T⁻¹ • ∫ t : ℝ, (Set.Ioi (0 : ℝ)).indicator f t) =
      T • ∫ u : ℝ, (Set.Ioi (0 : ℝ)).indicator (fun u ↦ f (T * u)) u := by rw [h]
  rwa [smul_smul, mul_inv_cancel₀ hT.ne', one_smul] at hinv

private lemma logDeriv_riemannZeta_conj {s : ℂ} (hs : s ≠ 1) :
    logDeriv riemannZeta (starRingEnd ℂ s) = starRingEnd ℂ (logDeriv riemannZeta s) := by
  have hd : HasDerivAt riemannZeta (deriv riemannZeta s) s :=
    (differentiableAt_riemannZeta hs).hasDerivAt
  have hd_conj : HasDerivAt riemannZeta (starRingEnd ℂ (deriv riemannZeta s))
      (starRingEnd ℂ s) := by
    rw [hasDerivAt_iff_tendsto_slope_zero]
    have hconj0 : Tendsto (starRingEnd ℂ) (𝓝[≠] (0 : ℂ)) (𝓝 (0 : ℂ)) := by
      simpa using (Complex.continuous_conj.continuousAt (x := (0 : ℂ))).tendsto.mono_left
        nhdsWithin_le_nhds
    have hconj_nhds : Tendsto (starRingEnd ℂ) (𝓝[≠] (0 : ℂ)) (𝓝[≠] (0 : ℂ)) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hconj0
        (eventually_nhdsWithin_of_forall fun w hw ↦ by
          change starRingEnd ℂ w ≠ 0
          intro h0; exact hw (by simpa using congrArg (starRingEnd ℂ) h0))
    have hlim := Complex.continuous_conj.continuousAt.tendsto.comp
      ((hasDerivAt_iff_tendsto_slope_zero.mp hd).comp hconj_nhds)
    refine hlim.congr' ?_
    have hnhds : {w : ℂ | s + starRingEnd ℂ w ≠ 1} ∈ 𝓝[≠] (0 : ℂ) :=
      nhdsWithin_le_nhds ((isOpen_ne.preimage (by fun_prop)).mem_nhds (by simpa using hs))
    filter_upwards [hnhds] with w hw1
    simp only [Function.comp_def, smul_eq_mul]
    have hadd : starRingEnd ℂ s + w = starRingEnd ℂ (s + starRingEnd ℂ w) := by
      rw [map_add, RingHomCompTriple.comp_apply, RingHom.id_apply]
    rw [hadd, ExplicitPrimeAbundancy.riemannZeta_conj hw1,
      ExplicitPrimeAbundancy.riemannZeta_conj hs, map_mul, map_inv₀,
      RingHomCompTriple.comp_apply, RingHom.id_apply, ← map_sub]
  rw [logDeriv_apply, logDeriv_apply, hd_conj.deriv,
    ExplicitPrimeAbundancy.riemannZeta_conj hs, ← map_div₀]

private lemma mellinTransform_real_conj (W : ℝ → ℝ) (s : ℂ) :
    starRingEnd ℂ (mellinTransform (fun u ↦ (W u : ℂ)) s) =
      mellinTransform (fun u ↦ (W u : ℂ)) (starRingEnd ℂ s) := by
  rw [mellinTransform_def, mellinTransform_def, ← integral_conj]
  refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun u hu ↦ ?_
  rw [map_mul, Complex.conj_ofReal]
  congr 1
  have hu_arg : (u : ℂ).arg ≠ Real.pi := by
    rw [Complex.arg_ofReal_of_nonneg hu.le]; exact Real.pi_ne_zero.symm
  have h1 := Complex.cpow_conj (u : ℂ) (s - 1) hu_arg
  rw [Complex.conj_ofReal, map_sub, map_one] at h1
  exact h1.symm

/-- Vertical Mellin integral `Q_x(t)` truncated to imaginary height `[-K, K]`. -/
noncomputable def contourRemainderQTrunc (W : ℝ → ℝ) (x K t : ℝ) : ℂ :=
  -(1 / (2 * (Real.pi : ℂ))) *
    ∫ y in Set.Icc (-K) K,
      logDeriv riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * Complex.I +
        ((eta : ℂ) + (y : ℂ) * Complex.I)) *
      (x : ℂ) ^ ((eta : ℂ) + (y : ℂ) * Complex.I) *
      mellinTransform (fun u ↦ (W u : ℂ)) ((eta : ℂ) + (y : ℂ) * Complex.I)

private lemma contourRemainderQ_eq_neg_inv_two_pi (W : ℝ → ℝ) (x t : ℝ) :
    contourRemainderQ W x t =
      -(1 / (2 * (Real.pi : ℂ))) *
        ∫ y : ℝ,
          logDeriv riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * Complex.I +
            ((eta : ℂ) + (y : ℂ) * Complex.I)) *
          (x : ℂ) ^ ((eta : ℂ) + (y : ℂ) * Complex.I) *
          mellinTransform (fun u ↦ (W u : ℂ)) ((eta : ℂ) + (y : ℂ) * Complex.I) := by
  rw [contourRemainderQ_def]
  have h1 : (∫ y : ℝ, logDeriv riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * Complex.I +
        ((eta : ℂ) + (y : ℂ) * Complex.I)) *
        (x : ℂ) ^ ((eta : ℂ) + (y : ℂ) * Complex.I) *
        mellinTransform (fun u ↦ (W u : ℂ)) ((eta : ℂ) + (y : ℂ) * Complex.I) * Complex.I) =
      (∫ y : ℝ, logDeriv riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * Complex.I +
        ((eta : ℂ) + (y : ℂ) * Complex.I)) *
        (x : ℂ) ^ ((eta : ℂ) + (y : ℂ) * Complex.I) *
        mellinTransform (fun u ↦ (W u : ℂ)) ((eta : ℂ) + (y : ℂ) * Complex.I)) * Complex.I :=
    MeasureTheory.integral_mul_const _ _
  rw [h1]
  have hpi : (2 * (Real.pi : ℂ)) ≠ 0 :=
    mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  field_simp [hpi, Complex.I_ne_zero]

private lemma log_two_add_abs_add_le_moment (t y : ℝ) :
    Real.log (2 + |t + y|) ≤ (1 / Real.log 2) * Real.log (2 + |t|) * (1 + |y|) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have ht2 : (2 : ℝ) ≤ 2 + |t| := by linarith [abs_nonneg t]
  have hlog_t : Real.log 2 ≤ Real.log (2 + |t|) := Real.log_le_log (by norm_num) ht2
  have hprod : 2 + |t + y| ≤ (2 + |t|) * (1 + |y|) := by
    have := abs_add_le t y
    nlinarith [abs_nonneg t, abs_nonneg y]
  have hlog_sum : Real.log (2 + |t + y|) ≤ Real.log (2 + |t|) + Real.log (1 + |y|) :=
    (Real.log_le_log (by positivity) hprod).trans_eq
      (Real.log_mul (by positivity) (by positivity))
  have hlog_y : Real.log (1 + |y|) ≤ |y| := by
    linarith [Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < 1 + |y|)]
  have h1_le : (1 : ℝ) ≤ (1 / Real.log 2) * Real.log (2 + |t|) := by
    rw [one_div_mul_eq_div, one_le_div hlog2]; exact hlog_t
  have hy_le : |y| ≤ (1 / Real.log 2) * Real.log (2 + |t|) * |y| := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right h1_le (abs_nonneg y)
  have hlog2_le : Real.log 2 ≤ 1 := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hlog_le : Real.log (2 + |t|) ≤ (1 / Real.log 2) * Real.log (2 + |t|) * 1 := by
    rw [mul_one]
    exact le_mul_of_one_le_left (Real.log_nonneg (by linarith [abs_nonneg t]))
      ((one_le_div hlog2).mpr hlog2_le)
  linarith [show (1 / Real.log 2) * Real.log (2 + |t|) * (1 + |y|) =
      (1 / Real.log 2) * Real.log (2 + |t|) * 1 +
        (1 / Real.log 2) * Real.log (2 + |t|) * |y| by ring]

/-- Rapid tail bound for `Q_x(t) - Q_x^{≤K}(t)` on `Re s = η` (`(4.11)`). -/
theorem norm_contourRemainderQ_sub_trunc_le {ϑ ν : ℝ}
    (hrat : ZetaRatiosHypothesis ϑ ν) {h : ℕ} (hh : 1 ≤ h) {W : ℝ → ℝ}
    (hW : IsSmoothCompactWeight h W) {M : ℝ} (hM : 0 ≤ M) :
    ∃ C > 0, ∀ x : ℝ, 2 ≤ x → ∀ K : ℝ, 0 ≤ K → ∀ t : ℝ,
      ‖contourRemainderQ W x t - contourRemainderQTrunc W x K t‖ ≤
        C * x ^ eta * (Real.log (2 + |t|)) ^ 2 * (1 + K) ^ (-M) := by
  obtain ⟨C₁, hC₁, hlogd⟩ := exists_norm_logDeriv_riemannZeta_sigma0_le hrat
  obtain ⟨C₂, hC₂, hdec⟩ := mellinTransform_smoothCompact_rpow_decay hh hW eta eta (M + 4)
  let C₀ : ℝ := C₁ * (1 / Real.log 2) ^ 2 * C₂ * 2
  let C : ℝ := (2 * Real.pi)⁻¹ * (C₀ * ∫ y : ℝ, (1 + y ^ 2)⁻¹) + 1
  refine ⟨C, by positivity, fun x hx K hK t ↦ ?_⟩
  have hx_pos : 0 < x := by linarith
  let F : ℝ → ℂ := fun y ↦
    logDeriv riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * Complex.I +
      ((eta : ℂ) + (y : ℂ) * Complex.I)) *
    (x : ℂ) ^ ((eta : ℂ) + (y : ℂ) * Complex.I) *
    mellinTransform (fun u ↦ (W u : ℂ)) ((eta : ℂ) + (y : ℂ) * Complex.I)
  have hF_cont : Continuous F := by
    let U : Set ℂ := {s : ℂ | 35 / 64 < s.re ∧ s.re < 37 / 64}
    have hlogd_cont : ContinuousOn (logDeriv riemannZeta) U := by
      refine (differentiableOn_riemannZeta.deriv isOpen_ne |>.mono fun s hs ↦ ?_).continuousOn.div
        (differentiableOn_riemannZeta.mono fun s hs ↦ ?_).continuousOn fun s hs ↦
          riemannZeta_ne_zero_of_ratios hrat (by linarith [hs.1] : (35 / 64 : ℝ) ≤ s.re)
            (by linarith [hs.2] : s.re ≤ 37 / 64)
      · intro h1; have hre := congrArg Complex.re h1; simp only [one_re] at hre; linarith [hs.2]
      · intro h1; have hre := congrArg Complex.re h1; simp only [one_re] at hre; linarith [hs.2]
    have hmap : Continuous fun y : ℝ ↦
        (1 / 2 : ℂ) + (t : ℂ) * Complex.I + ((eta : ℂ) + (y : ℂ) * Complex.I) := by fun_prop
    refine ((hlogd_cont.comp_continuous hmap fun y ↦ ?_).mul
      (Continuous.const_cpow (by fun_prop) (Or.inl (Complex.ofReal_ne_zero.mpr hx_pos.ne')))).mul
      ((mellinTransform_smoothCompact_differentiable hh hW).continuous.comp (by fun_prop))
    simp only [U, Set.mem_ofPred_eq, add_re, div_ofNat_re, one_re, mul_re, ofReal_re, I_re,
      mul_zero, ofReal_im, I_im, mul_one, sub_self, add_zero, eta_def]
    constructor <;> norm_num
  have hF_dom : ∀ y : ℝ,
      ‖F y‖ ≤ (C₀ * x ^ eta * (Real.log (2 + |t|)) ^ 2) * (1 + y ^ 2)⁻¹ := by
    intro y
    dsimp only [F]; rw [norm_mul, norm_mul]
    have hw_eq : (1 / 2 : ℂ) + (t : ℂ) * Complex.I + ((eta : ℂ) + (y : ℂ) * Complex.I) =
        (sigma0 : ℂ) + ((t + y : ℝ) : ℂ) * Complex.I := by
      rw [sigma0_def]; push_cast; ring
    have hld := hlogd (t + y); rw [← hw_eq] at hld
    have hlog_sq : (Real.log (2 + |t + y|)) ^ 2 ≤
        ((1 / Real.log 2) ^ 2 * (Real.log (2 + |t|)) ^ 2) * (1 + |y|) ^ 2 := by
      have hlin := log_two_add_abs_add_le_moment t y
      have hsq := pow_le_pow_left₀ (Real.log_nonneg (by linarith [abs_nonneg (t + y)])) hlin 2
      exact hsq.trans_eq (by ring)
    have hpow : ‖(x : ℂ) ^ ((eta : ℂ) + (y : ℂ) * Complex.I)‖ = x ^ eta := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hx_pos]; simp
    have hmel := hdec ((eta : ℂ) + (y : ℂ) * Complex.I) (by simp) (by simp)
    have him : ((eta : ℂ) + (y : ℂ) * Complex.I).im = y := by simp
    rw [him] at hmel
    have hM_le : (1 + |y|) ^ (-(M + 4)) ≤ (1 + |y|) ^ (-4 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith [abs_nonneg y]) (by linarith)
    have hy_comb : (1 + |y|) ^ 2 * (1 + |y|) ^ (-(M + 4)) ≤ 2 * (1 + y ^ 2)⁻¹ := by
      have hy1 : 0 < 1 + |y| := by linarith [abs_nonneg y]
      have h1 : (1 + |y|) ^ 2 * (1 + |y|) ^ (-(M + 4)) ≤ (1 + |y|) ^ 2 * (1 + |y|) ^ (-4 : ℝ) :=
        mul_le_mul_of_nonneg_left hM_le (sq_nonneg _)
      have h4 : (1 + |y|) ^ 2 * (1 + |y|) ^ (-4 : ℝ) ≤ 2 * (1 + y ^ 2)⁻¹ := by
        rw [show (1 + |y|) ^ 2 = (1 + |y|) ^ (2 : ℝ) by norm_cast, ← Real.rpow_add hy1]
        norm_num
        rw [← one_div, ← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith [abs_nonneg y, sq_abs y]
      exact h1.trans h4
    calc ‖logDeriv riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * Complex.I +
          ((eta : ℂ) + (y : ℂ) * Complex.I))‖ *
          ‖(x : ℂ) ^ ((eta : ℂ) + (y : ℂ) * Complex.I)‖ *
          ‖mellinTransform (fun u ↦ (W u : ℂ)) ((eta : ℂ) + (y : ℂ) * Complex.I)‖
        ≤ (C₁ * ((1 / Real.log 2) ^ 2 * (Real.log (2 + |t|)) ^ 2 * (1 + |y|) ^ 2)) *
            x ^ eta * (C₂ * (1 + |y|) ^ (-(M + 4))) := by
          refine mul_le_mul (mul_le_mul (hld.trans (mul_le_mul_of_nonneg_left hlog_sq hC₁.le))
            hpow.le (norm_nonneg _) (by positivity)) hmel (norm_nonneg _) (by positivity)
      _ = (C₁ * (1 / Real.log 2) ^ 2 * C₂ * x ^ eta * (Real.log (2 + |t|)) ^ 2) *
            ((1 + |y|) ^ 2 * (1 + |y|) ^ (-(M + 4))) := by ring
      _ ≤ (C₁ * (1 / Real.log 2) ^ 2 * C₂ * x ^ eta * (Real.log (2 + |t|)) ^ 2) *
            (2 * (1 + y ^ 2)⁻¹) := by gcongr
      _ = (C₀ * x ^ eta * (Real.log (2 + |t|)) ^ 2) * (1 + y ^ 2)⁻¹ := by
          dsimp only [C₀]; ring
  have hF_int : Integrable F :=
    (integrable_inv_one_add_sq.const_mul
      (C₀ * x ^ eta * (Real.log (2 + |t|)) ^ 2)).mono hF_cont.aestronglyMeasurable
      (Filter.Eventually.of_forall fun y ↦ by
        have hnn : 0 ≤ C₀ * x ^ eta * (Real.log (2 + |t|)) ^ 2 * (1 + y ^ 2)⁻¹ := by positivity
        rw [Real.norm_of_nonneg hnn]; exact hF_dom y)
  have hdiff_eq : contourRemainderQ W x t - contourRemainderQTrunc W x K t =
      -(1 / (2 * (Real.pi : ℂ))) * ∫ y in (Set.Icc (-K) K)ᶜ, F y := by
    rw [contourRemainderQ_eq_neg_inv_two_pi, contourRemainderQTrunc,
      ← mul_sub, ← integral_add_compl measurableSet_Icc hF_int]
    ring
  rw [hdiff_eq, norm_mul, norm_neg, one_div, norm_inv, norm_mul,
    Complex.norm_real, Real.norm_of_nonneg (by positivity), show ‖(2 : ℂ)‖ = 2 by norm_num]
  have hdom_tail : ∀ y ∈ (Set.Icc (-K) K)ᶜ,
      ‖F y‖ ≤ (C₀ * x ^ eta * (Real.log (2 + |t|)) ^ 2 * (1 + K) ^ (-M)) * (1 + y ^ 2)⁻¹ := by
    intro y hy
    have hK_lt : K < |y| := by
      rw [Set.mem_compl_iff, Set.mem_Icc, not_and_or, not_le, not_le] at hy
      rcases hy with h1 | h2
      · rw [abs_of_neg (by linarith)]; linarith
      · rw [abs_of_pos (by linarith)]; linarith
    dsimp only [F]; rw [norm_mul, norm_mul]
    have hw_eq : (1 / 2 : ℂ) + (t : ℂ) * Complex.I + ((eta : ℂ) + (y : ℂ) * Complex.I) =
        (sigma0 : ℂ) + ((t + y : ℝ) : ℂ) * Complex.I := by
      rw [sigma0_def]; push_cast; ring
    have hld := hlogd (t + y); rw [← hw_eq] at hld
    have hlog_sq : (Real.log (2 + |t + y|)) ^ 2 ≤
        ((1 / Real.log 2) ^ 2 * (Real.log (2 + |t|)) ^ 2) * (1 + |y|) ^ 2 := by
      have hlin := log_two_add_abs_add_le_moment t y
      have hsq := pow_le_pow_left₀ (Real.log_nonneg (by linarith [abs_nonneg (t + y)])) hlin 2
      exact hsq.trans_eq (by ring)
    have hpow : ‖(x : ℂ) ^ ((eta : ℂ) + (y : ℂ) * Complex.I)‖ = x ^ eta := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hx_pos]; simp
    have hmel := hdec ((eta : ℂ) + (y : ℂ) * Complex.I) (by simp) (by simp)
    have him : ((eta : ℂ) + (y : ℂ) * Complex.I).im = y := by simp
    rw [him] at hmel
    have hK_pow : (1 + |y|) ^ (-M) ≤ (1 + K) ^ (-M) :=
      Real.rpow_le_rpow_of_nonpos (by linarith) (by linarith) (by linarith)
    have hy_comb : (1 + |y|) ^ 2 * (1 + |y|) ^ (-(M + 4)) ≤ 2 * (1 + K) ^ (-M) * (1 + y ^ 2)⁻¹ := by
      have hy1 : 0 < 1 + |y| := by linarith [abs_nonneg y]
      have hsplit : (1 + |y|) ^ (-(M + 4)) = (1 + |y|) ^ (-M) * (1 + |y|) ^ (-4 : ℝ) := by
        rw [← Real.rpow_add hy1]; congr 1; ring
      have h4 : (1 + |y|) ^ 2 * (1 + |y|) ^ (-4 : ℝ) ≤ 2 * (1 + y ^ 2)⁻¹ := by
        rw [show (1 + |y|) ^ 2 = (1 + |y|) ^ (2 : ℝ) by norm_cast, ← Real.rpow_add hy1]
        norm_num
        rw [← one_div, ← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith [abs_nonneg y, sq_abs y]
      calc (1 + |y|) ^ 2 * (1 + |y|) ^ (-(M + 4))
          = (1 + |y|) ^ (-M) * ((1 + |y|) ^ 2 * (1 + |y|) ^ (-4 : ℝ)) := by rw [hsplit]; ring
        _ ≤ (1 + K) ^ (-M) * (2 * (1 + y ^ 2)⁻¹) :=
            mul_le_mul hK_pow h4 (by positivity) (by positivity)
        _ = 2 * (1 + K) ^ (-M) * (1 + y ^ 2)⁻¹ := by ring
    calc ‖logDeriv riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * Complex.I +
          ((eta : ℂ) + (y : ℂ) * Complex.I))‖ *
          ‖(x : ℂ) ^ ((eta : ℂ) + (y : ℂ) * Complex.I)‖ *
          ‖mellinTransform (fun u ↦ (W u : ℂ)) ((eta : ℂ) + (y : ℂ) * Complex.I)‖
        ≤ (C₁ * ((1 / Real.log 2) ^ 2 * (Real.log (2 + |t|)) ^ 2 * (1 + |y|) ^ 2)) *
            x ^ eta * (C₂ * (1 + |y|) ^ (-(M + 4))) := by
          refine mul_le_mul (mul_le_mul (hld.trans (mul_le_mul_of_nonneg_left hlog_sq hC₁.le))
            hpow.le (norm_nonneg _) (by positivity)) hmel (norm_nonneg _) (by positivity)
      _ = (C₁ * (1 / Real.log 2) ^ 2 * C₂ * x ^ eta * (Real.log (2 + |t|)) ^ 2) *
            ((1 + |y|) ^ 2 * (1 + |y|) ^ (-(M + 4))) := by ring
      _ ≤ (C₁ * (1 / Real.log 2) ^ 2 * C₂ * x ^ eta * (Real.log (2 + |t|)) ^ 2) *
            (2 * (1 + K) ^ (-M) * (1 + y ^ 2)⁻¹) := by gcongr
      _ = (C₀ * x ^ eta * (Real.log (2 + |t|)) ^ 2 * (1 + K) ^ (-M)) * (1 + y ^ 2)⁻¹ := by
          dsimp only [C₀]; ring
  have hint_tail : ‖∫ y in (Set.Icc (-K) K)ᶜ, F y‖ ≤
      (C₀ * x ^ eta * (Real.log (2 + |t|)) ^ 2 * (1 + K) ^ (-M)) * ∫ y : ℝ, (1 + y ^ 2)⁻¹ := by
    calc ‖∫ y in (Set.Icc (-K) K)ᶜ, F y‖
        ≤ ∫ y in (Set.Icc (-K) K)ᶜ, ‖F y‖ := MeasureTheory.norm_integral_le_integral_norm _
      _ ≤ ∫ y in (Set.Icc (-K) K)ᶜ,
            (C₀ * x ^ eta * (Real.log (2 + |t|)) ^ 2 * (1 + K) ^ (-M)) * (1 + y ^ 2)⁻¹ :=
          MeasureTheory.setIntegral_mono_on hF_int.integrableOn.norm
            (integrable_inv_one_add_sq.const_mul _).integrableOn measurableSet_Icc.compl hdom_tail
      _ ≤ ∫ y : ℝ, (C₀ * x ^ eta * (Real.log (2 + |t|)) ^ 2 * (1 + K) ^ (-M)) * (1 + y ^ 2)⁻¹ :=
          MeasureTheory.setIntegral_le_integral (integrable_inv_one_add_sq.const_mul _)
            (Filter.Eventually.of_forall fun _ ↦ by positivity)
      _ = (C₀ * x ^ eta * (Real.log (2 + |t|)) ^ 2 * (1 + K) ^ (-M)) * ∫ y : ℝ, (1 + y ^ 2)⁻¹ :=
          MeasureTheory.integral_const_mul _ _
  have hlog_ge : 0 ≤ Real.log (2 + |t|) := Real.log_nonneg (by linarith [abs_nonneg t])
  calc (2 * Real.pi)⁻¹ * ‖∫ y in (Set.Icc (-K) K)ᶜ, F y‖
      ≤ (2 * Real.pi)⁻¹ * ((C₀ * x ^ eta * (Real.log (2 + |t|)) ^ 2 * (1 + K) ^ (-M)) *
          ∫ y : ℝ, (1 + y ^ 2)⁻¹) := by gcongr
    _ ≤ C * x ^ eta * (Real.log (2 + |t|)) ^ 2 * (1 + K) ^ (-M) := by
        dsimp only [C]
        have : 0 ≤ x ^ eta * (Real.log (2 + |t|)) ^ 2 * (1 + K) ^ (-M) := by positivity
        nlinarith

/-- Double-integral expansion of `|Q_x^{≤K}(t)|^2` (`§4.2`). -/
theorem norm_sq_contourRemainderQTrunc_eq (W : ℝ → ℝ) {x K : ℝ} (hx : 0 < x)
    (hK : 0 ≤ K) (t : ℝ) :
    ((‖contourRemainderQTrunc W x K t‖ ^ 2 : ℝ) : ℂ) =
      ((1 / (2 * Real.pi) ^ 2 : ℝ) : ℂ) *
        ∫ y₁ in Set.Icc (-K) K, ∫ y₂ in Set.Icc (-K) K,
          (x : ℂ) ^ (((eta : ℂ) + (y₁ : ℂ) * Complex.I) + ((eta : ℂ) + (y₂ : ℂ) * Complex.I)) *
          mellinTransform (fun u ↦ (W u : ℂ)) ((eta : ℂ) + (y₁ : ℂ) * Complex.I) *
          mellinTransform (fun u ↦ (W u : ℂ)) ((eta : ℂ) + (y₂ : ℂ) * Complex.I) *
          (logDeriv riemannZeta ((1 / 2 : ℂ) + ((eta : ℂ) + (y₁ : ℂ) * Complex.I) +
            (t : ℂ) * Complex.I) *
           logDeriv riemannZeta ((1 / 2 : ℂ) + ((eta : ℂ) + (y₂ : ℂ) * Complex.I) -
            (t : ℂ) * Complex.I)) := by
  have _ := hK
  have hx_ne : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.ne'
  have hx_arg : (x : ℂ).arg ≠ Real.pi := by
    rw [Complex.arg_ofReal_of_nonneg hx.le]; exact Real.pi_ne_zero.symm
  have hconj_Q : starRingEnd ℂ (contourRemainderQTrunc W x K t) =
      -(1 / (2 * (Real.pi : ℂ))) *
        ∫ y₂ in Set.Icc (-K) K,
          logDeriv riemannZeta ((1 / 2 : ℂ) + ((eta : ℂ) + (y₂ : ℂ) * Complex.I) -
            (t : ℂ) * Complex.I) *
          (x : ℂ) ^ ((eta : ℂ) + (y₂ : ℂ) * Complex.I) *
          mellinTransform (fun u ↦ (W u : ℂ)) ((eta : ℂ) + (y₂ : ℂ) * Complex.I) := by
    rw [contourRemainderQTrunc, map_mul, map_neg, map_div₀, map_one, map_mul, map_ofNat,
      Complex.conj_ofReal, ← integral_conj]
    congr 1
    rw [← MeasureTheory.integral_indicator measurableSet_Icc,
      ← MeasureTheory.integral_indicator measurableSet_Icc,
      ← integral_neg_eq_self ((Set.Icc (-K) K).indicator _) volume]
    congr 1 with y₂
    by_cases hy : y₂ ∈ Set.Icc (-K) K
    · have hneg : -y₂ ∈ Set.Icc (-K) K := ⟨by linarith [hy.2], by linarith [hy.1]⟩
      rw [Set.indicator_of_mem hneg, Set.indicator_of_mem hy]
      have hs1 :
          (1 / 2 : ℂ) + (t : ℂ) * Complex.I + ((eta : ℂ) + ((-y₂ : ℝ) : ℂ) * Complex.I) ≠ 1 := by
        intro h1; have hre := congrArg Complex.re h1; simp [eta_def] at hre; norm_num at hre
      have hs_conj : starRingEnd ℂ
          ((1 / 2 : ℂ) + (t : ℂ) * Complex.I + ((eta : ℂ) + ((-y₂ : ℝ) : ℂ) * Complex.I)) =
          (1 / 2 : ℂ) + ((eta : ℂ) + (y₂ : ℂ) * Complex.I) - (t : ℂ) * Complex.I := by
        apply Complex.ext <;> simp; ring
      have he_conj : starRingEnd ℂ ((eta : ℂ) + ((-y₂ : ℝ) : ℂ) * Complex.I) =
          (eta : ℂ) + (y₂ : ℂ) * Complex.I := by
        apply Complex.ext <;> simp
      have hcpow_conj : starRingEnd ℂ ((x : ℂ) ^ ((eta : ℂ) + ((-y₂ : ℝ) : ℂ) * Complex.I)) =
          (x : ℂ) ^ ((eta : ℂ) + (y₂ : ℂ) * Complex.I) := by
        have h1 := Complex.cpow_conj (x : ℂ) ((eta : ℂ) + ((-y₂ : ℝ) : ℂ) * Complex.I) hx_arg
        rw [Complex.conj_ofReal, he_conj] at h1
        exact h1.symm
      rw [map_mul, map_mul, ← logDeriv_riemannZeta_conj hs1, hs_conj,
        hcpow_conj, mellinTransform_real_conj, he_conj]
    · have hneg : -y₂ ∉ Set.Icc (-K) K :=
        fun hm ↦ hy ⟨by linarith [hm.2], by linarith [hm.1]⟩
      rw [Set.indicator_of_notMem hneg, Set.indicator_of_notMem hy]
  have hnorm_sq : ((‖contourRemainderQTrunc W x K t‖ ^ 2 : ℝ) : ℂ) =
      contourRemainderQTrunc W x K t * starRingEnd ℂ (contourRemainderQTrunc W x K t) := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
  rw [hnorm_sq, hconj_Q]
  rw [contourRemainderQTrunc]
  set I₁ : ℂ := ∫ y₁ in Set.Icc (-K) K,
    logDeriv riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * Complex.I +
      ((eta : ℂ) + (y₁ : ℂ) * Complex.I)) *
    (x : ℂ) ^ ((eta : ℂ) + (y₁ : ℂ) * Complex.I) *
    mellinTransform (fun u ↦ (W u : ℂ)) ((eta : ℂ) + (y₁ : ℂ) * Complex.I)
  set I₂ : ℂ := ∫ y₂ in Set.Icc (-K) K,
    logDeriv riemannZeta ((1 / 2 : ℂ) + ((eta : ℂ) + (y₂ : ℂ) * Complex.I) -
      (t : ℂ) * Complex.I) *
    (x : ℂ) ^ ((eta : ℂ) + (y₂ : ℂ) * Complex.I) *
    mellinTransform (fun u ↦ (W u : ℂ)) ((eta : ℂ) + (y₂ : ℂ) * Complex.I)
  have hprod : I₁ * I₂ =
      ∫ y₁ in Set.Icc (-K) K, ∫ y₂ in Set.Icc (-K) K,
        (x : ℂ) ^ (((eta : ℂ) + (y₁ : ℂ) * Complex.I) + ((eta : ℂ) + (y₂ : ℂ) * Complex.I)) *
        mellinTransform (fun u ↦ (W u : ℂ)) ((eta : ℂ) + (y₁ : ℂ) * Complex.I) *
        mellinTransform (fun u ↦ (W u : ℂ)) ((eta : ℂ) + (y₂ : ℂ) * Complex.I) *
        (logDeriv riemannZeta ((1 / 2 : ℂ) + ((eta : ℂ) + (y₁ : ℂ) * Complex.I) +
          (t : ℂ) * Complex.I) *
         logDeriv riemannZeta ((1 / 2 : ℂ) + ((eta : ℂ) + (y₂ : ℂ) * Complex.I) -
          (t : ℂ) * Complex.I)) := by
    dsimp only [I₁]
    rw [← MeasureTheory.integral_mul_const]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Icc fun y₁ _ ↦ ?_
    dsimp only [I₂]
    rw [← MeasureTheory.integral_const_mul]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Icc fun y₂ _ ↦ ?_
    have hpow :
        (x : ℂ) ^ (((eta : ℂ) + (y₁ : ℂ) * Complex.I) + ((eta : ℂ) + (y₂ : ℂ) * Complex.I)) =
        (x : ℂ) ^ ((eta : ℂ) + (y₁ : ℂ) * Complex.I) *
        (x : ℂ) ^ ((eta : ℂ) + (y₂ : ℂ) * Complex.I) := Complex.cpow_add _ _ hx_ne
    have harg : (1 / 2 : ℂ) + (t : ℂ) * Complex.I + ((eta : ℂ) + (y₁ : ℂ) * Complex.I) =
        (1 / 2 : ℂ) + ((eta : ℂ) + (y₁ : ℂ) * Complex.I) + (t : ℂ) * Complex.I := by ring
    rw [hpow, harg]; ring
  calc -(1 / (2 * (Real.pi : ℂ))) * I₁ * (-(1 / (2 * (Real.pi : ℂ))) * I₂)
      = (1 / (2 * (Real.pi : ℂ)) ^ 2) * (I₁ * I₂) := by ring
    _ = ((1 / (2 * Real.pi) ^ 2 : ℝ) : ℂ) *
          ∫ y₁ in Set.Icc (-K) K, ∫ y₂ in Set.Icc (-K) K,
            (x : ℂ) ^
              (((eta : ℂ) + (y₁ : ℂ) * Complex.I) + ((eta : ℂ) + (y₂ : ℂ) * Complex.I)) *
            mellinTransform (fun u ↦ (W u : ℂ)) ((eta : ℂ) + (y₁ : ℂ) * Complex.I) *
            mellinTransform (fun u ↦ (W u : ℂ)) ((eta : ℂ) + (y₂ : ℂ) * Complex.I) *
            (logDeriv riemannZeta ((1 / 2 : ℂ) + ((eta : ℂ) + (y₁ : ℂ) * Complex.I) +
              (t : ℂ) * Complex.I) *
             logDeriv riemannZeta ((1 / 2 : ℂ) + ((eta : ℂ) + (y₂ : ℂ) * Complex.I) -
              (t : ℂ) * Complex.I)) := by
          rw [hprod]; push_cast; ring

end Papers.arxiv_2610_32672
