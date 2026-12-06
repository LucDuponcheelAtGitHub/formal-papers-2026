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

public import Papers.arxiv_2610_32672.MellinConvolution

import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ZetaBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Ratios Error Integration (`§4.2`, `(4.12)`--`(4.15)`)

Formalization of Section 4.2 (`\label{subsec:ratios-error}`, `(4.12)`--`(4.15)`) of SeungJu Lee,
*The Hardy--Littlewood asymptotic for prime pairs of fixed even difference from a uniform
zeta-ratios conjecture* (`arXiv:2610.32672`).

## Main declarations

- `Papers.«arxiv-2610.32672».admissible_timeWeight_integral_log_pow_le`: uniform bound
  `∫_0^∞ |g(t / T)| (log(2 + t))^4 dt ≤ C T (log(2 + T))^4` for `T ≥ 2`.
- `Papers.«arxiv-2610.32672».ibp_shift_time_integral`: integration by parts identity `(4.12)`
  for `∫_0^∞ g(t / T) (f(t) - M'(t)) dt = - (1 / T) ∫_0^∞ g'(U / T) E_{a,b}(U) dU`.
- `Papers.«arxiv-2610.32672».norm_ibp_error_le`: combined large-time (`(4.13)`) and small-time
  (`(4.14)`) uniform bound on the integrated-by-parts remainder in `(4.15)`.

## Formalization notes

None.
-/

@[expose] public section

open Complex Real Filter Set Finset MeasureTheory Topology
open scoped ArithmeticFunction.vonMangoldt BigOperators Interval ComplexConjugate

namespace Papers.arxiv_2610_32672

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

/-- Uniform time-integral bound `∫_0^∞ |g(t / T)| (log(2 + t))^4 dt ≤ C T (log(2 + T))^4`
for `T ≥ 2`. -/
theorem admissible_timeWeight_integral_log_pow_le {h : ℕ} {g : ℝ → ℝ}
    (hg : g = timeWeightPlus h ∨ g = timeWeightMinus h) :
    ∃ C > 0, ∀ T : ℝ, 2 ≤ T →
      IntegrableOn (fun t : ℝ ↦ |g (t / T)| * (Real.log (2 + t)) ^ 4) (Set.Ioi 0) ∧
      ∫ t in Set.Ioi (0 : ℝ), |g (t / T)| * (Real.log (2 + t)) ^ 4 ≤
        C * T * (Real.log (2 + T)) ^ 4 := by
  have hadm := isAdmissible_either hg
  obtain ⟨hcont, _, _, _, _, _, hdec, _⟩ := hadm
  have hgu_int : Integrable (fun u : ℝ ↦ |g u| * (1 + u) ^ 4) := by
    have hcont' : Continuous (fun u : ℝ ↦ |g u| * (1 + u) ^ 4) :=
      hcont.continuous.abs.mul (by fun_prop)
    obtain ⟨C₀, hC₀, hb₀⟩ := hdec 0
    obtain ⟨C₆, hC₆, hb₆⟩ := hdec 6
    let M : ℝ := 16 * (C₀ + C₆) + 1
    refine (integrable_inv_one_add_sq.const_mul M).mono hcont'.aestronglyMeasurable ?_
    filter_upwards with u
    have hpos : 0 < 1 + u ^ 2 := by positivity
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity),
      le_mul_inv_iff₀ hpos]
    have h0 : |g u| ≤ C₀ := by simpa using hb₀ u
    have h6 : |u| ^ 6 * |g u| ≤ C₆ := hb₆ u
    have h1u : (1 + u) ^ 4 * (1 + u ^ 2) ≤ 16 * (1 + |u| ^ 6) := by
      have h1 : |1 + u| ≤ 1 + |u| := by simpa using abs_add_le 1 u
      have h2 : (1 + u) ^ 4 ≤ (1 + |u|) ^ 4 := by
        have hsq : (1 + u) ^ 2 ≤ (1 + |u|) ^ 2 := by
          rw [← sq_abs (1 + u)]
          exact pow_le_pow_left₀ (abs_nonneg _) h1 2
        rw [show (1 + u) ^ 4 = ((1 + u) ^ 2) ^ 2 by ring,
          show (1 + |u|) ^ 4 = ((1 + |u|) ^ 2) ^ 2 by ring]
        exact pow_le_pow_left₀ (sq_nonneg _) hsq 2
      have h3 : (1 + |u|) ^ 4 ≤ 8 * (1 + |u| ^ 4) := by
        nlinarith [sq_nonneg (|u| - 1), sq_nonneg (|u| ^ 2 - 1), abs_nonneg u]
      have h4 : (1 + |u| ^ 4) * (1 + u ^ 2) ≤ 2 * (1 + |u| ^ 6) := by
        rw [← sq_abs u]
        nlinarith [sq_nonneg (|u| ^ 2 - 1), sq_nonneg (|u| ^ 2 - |u|), abs_nonneg u]
      nlinarith [sq_nonneg (1 + u), sq_nonneg u]
    calc |g u| * (1 + u) ^ 4 * (1 + u ^ 2)
        = |g u| * ((1 + u) ^ 4 * (1 + u ^ 2)) := by ring
      _ ≤ |g u| * (16 * (1 + |u| ^ 6)) := by gcongr
      _ = 16 * (|g u| + |u| ^ 6 * |g u|) := by ring
      _ ≤ 16 * (C₀ + C₆) := by gcongr
      _ ≤ M := by dsimp only [M]; linarith
  let I₀ : ℝ := ∫ u in Set.Ioi (0 : ℝ), |g u| * (1 + u) ^ 4
  let C : ℝ := (1 / Real.log 2) ^ 4 * I₀ + 1
  have hI₀_nn : 0 ≤ I₀ :=
    MeasureTheory.setIntegral_nonneg measurableSet_Ioi fun _ _ ↦ by positivity
  refine ⟨C, by positivity, fun T hT ↦ ?_⟩
  have hT_pos : 0 < T := by linarith
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hpt : ∀ t ∈ Set.Ioi (0 : ℝ),
      |g (t / T)| * (Real.log (2 + t)) ^ 4 ≤
        ((1 / Real.log 2) ^ 4 * (Real.log (2 + T)) ^ 4) * (|g (t / T)| * (1 + t / T) ^ 4) := by
    intro t ht
    have ht_pos : 0 < t := Set.mem_Ioi.mp ht
    have hprod : 2 + t ≤ (2 + T) * (1 + t / T) := by
      have hdiv : T * (t / T) = t := mul_div_cancel₀ t hT_pos.ne'
      nlinarith [div_pos ht_pos hT_pos]
    have hlog_le : Real.log (2 + t) ≤ (1 / Real.log 2) * Real.log (2 + T) * (1 + t / T) := by
      have h1 : Real.log (2 + t) ≤ Real.log (2 + T) + Real.log (1 + t / T) :=
        (Real.log_le_log (by positivity) hprod).trans_eq
          (Real.log_mul (by positivity) (by positivity))
      have h2 : Real.log (1 + t / T) ≤ t / T := by
        linarith [Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < 1 + t / T)]
      have h1_le : (1 : ℝ) ≤ (1 / Real.log 2) * Real.log (2 + T) := by
        rw [one_div_mul_eq_div, one_le_div hlog2]
        exact Real.log_le_log (by norm_num) (by linarith)
      have hlog2_le : Real.log 2 ≤ 1 := by
        linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
      have h3 : Real.log (2 + T) ≤ (1 / Real.log 2) * Real.log (2 + T) * 1 := by
        rw [mul_one]
        exact le_mul_of_one_le_left (Real.log_nonneg (by linarith))
          ((one_le_div hlog2).mpr hlog2_le)
      have h4 : t / T ≤ (1 / Real.log 2) * Real.log (2 + T) * (t / T) := by
        simpa only [one_mul] using mul_le_mul_of_nonneg_right h1_le (div_nonneg ht_pos.le hT_pos.le)
      linarith [show (1 / Real.log 2) * Real.log (2 + T) * (1 + t / T) =
        (1 / Real.log 2) * Real.log (2 + T) * 1 +
          (1 / Real.log 2) * Real.log (2 + T) * (t / T) by ring]
    have hpow4 : (Real.log (2 + t)) ^ 4 ≤
        (1 / Real.log 2) ^ 4 * (Real.log (2 + T)) ^ 4 * (1 + t / T) ^ 4 :=
      (pow_le_pow_left₀ (Real.log_nonneg (by linarith)) hlog_le 4).trans_eq (by ring)
    calc |g (t / T)| * (Real.log (2 + t)) ^ 4
        ≤ |g (t / T)| * ((1 / Real.log 2) ^ 4 * (Real.log (2 + T)) ^ 4 * (1 + t / T) ^ 4) :=
          mul_le_mul_of_nonneg_left hpow4 (abs_nonneg _)
      _ = ((1 / Real.log 2) ^ 4 * (Real.log (2 + T)) ^ 4) * (|g (t / T)| * (1 + t / T) ^ 4) := by
          ring
  have hscaled_int : Integrable (fun t : ℝ ↦ |g (t / T)| * (1 + t / T) ^ 4) := by
    simpa [div_eq_mul_inv, mul_comm] using hgu_int.comp_mul_left' (inv_ne_zero hT_pos.ne')
  have hcont_lhs : ContinuousOn (fun t : ℝ ↦ |g (t / T)| * (Real.log (2 + t)) ^ 4) (Set.Ioi 0) := by
    refine (hcont.continuous.comp (by fun_prop)).abs.continuousOn.mul ?_
    refine (Real.continuousOn_log.pow 4).comp (by fun_prop) fun t ht ↦ ?_
    exact ne_of_gt (by linarith [Set.mem_Ioi.mp ht])
  have hint_lhs : IntegrableOn (fun t : ℝ ↦ |g (t / T)| * (Real.log (2 + t)) ^ 4) (Set.Ioi 0) :=
    (hscaled_int.const_mul _).integrableOn.mono'
      (hcont_lhs.aestronglyMeasurable measurableSet_Ioi)
      ((ae_restrict_mem measurableSet_Ioi).mono fun t ht ↦ by
        rw [Real.norm_of_nonneg (by positivity)]; exact hpt t ht)
  refine ⟨hint_lhs, ?_⟩
  have hsubst : ∫ t in Set.Ioi (0 : ℝ), |g (t / T)| * (1 + t / T) ^ 4 = T * I₀ := by
    rw [integral_Ioi_comp_mul_left _ hT_pos, smul_eq_mul]
    congr 1
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ ?_
    rw [mul_div_cancel_left₀ u hT_pos.ne']
  calc ∫ t in Set.Ioi (0 : ℝ), |g (t / T)| * (Real.log (2 + t)) ^ 4
      ≤ ∫ t in Set.Ioi (0 : ℝ),
          ((1 / Real.log 2) ^ 4 * (Real.log (2 + T)) ^ 4) * (|g (t / T)| * (1 + t / T) ^ 4) :=
        MeasureTheory.setIntegral_mono_on hint_lhs (hscaled_int.const_mul _).integrableOn
          measurableSet_Ioi hpt
    _ = ((1 / Real.log 2) ^ 4 * (Real.log (2 + T)) ^ 4) * (T * I₀) := by
        rw [MeasureTheory.integral_const_mul, hsubst]
    _ = ((1 / Real.log 2) ^ 4 * I₀) * T * (Real.log (2 + T)) ^ 4 := by ring
    _ ≤ C * T * (Real.log (2 + T)) ^ 4 := by
        dsimp only [C]
        have : 0 ≤ T * (Real.log (2 + T)) ^ 4 :=
          mul_nonneg hT_pos.le (pow_nonneg (Real.log_nonneg (by linarith)) 4)
        nlinarith

private lemma logDeriv_riemannZeta_continuousOn_strip {ϑ ν : ℝ} (hrat : ZetaRatiosHypothesis ϑ ν) :
    ContinuousOn (logDeriv riemannZeta) {s : ℂ | 35 / 64 < s.re ∧ s.re < 37 / 64} := by
  refine (differentiableOn_riemannZeta.deriv isOpen_ne |>.mono fun s hs ↦ ?_).continuousOn.div
    (differentiableOn_riemannZeta.mono fun s hs ↦ ?_).continuousOn fun s hs ↦
      riemannZeta_ne_zero_of_ratios hrat (by linarith [hs.1] : (35 / 64 : ℝ) ≤ s.re)
        (by linarith [hs.2] : s.re ≤ 37 / 64)
  · intro h1; have hre := congrArg Complex.re h1; simp only [one_re] at hre; linarith [hs.2]
  · intro h1; have hre := congrArg Complex.re h1; simp only [one_re] at hre; linarith [hs.2]

private lemma shift_prod_continuous {ϑ ν : ℝ} (hrat : ZetaRatiosHypothesis ϑ ν)
    {a b : ℂ} (ha : a.re = eta) (hb : b.re = eta) :
    Continuous (fun t : ℝ ↦
      logDeriv riemannZeta ((1 / 2 : ℂ) + a + (t : ℂ) * Complex.I) *
      logDeriv riemannZeta ((1 / 2 : ℂ) + b - (t : ℂ) * Complex.I)) := by
  have hc := logDeriv_riemannZeta_continuousOn_strip hrat
  have h1 : Continuous (fun t : ℝ ↦
      logDeriv riemannZeta ((1 / 2 : ℂ) + a + (t : ℂ) * Complex.I)) :=
    hc.comp_continuous (by fun_prop) fun t ↦ by
      simp [ha, eta_def]; constructor <;> norm_num
  have h2 : Continuous (fun t : ℝ ↦
      logDeriv riemannZeta ((1 / 2 : ℂ) + b - (t : ℂ) * Complex.I)) :=
    hc.comp_continuous (by fun_prop) fun t ↦ by
      simp [hb, eta_def]; constructor <;> norm_num
  exact h1.mul h2

private lemma schwartz_poly_integrableOn_and_tendsto {q : ℝ → ℝ} (hq_cont : Continuous q)
    (hq_dec : ∀ N : ℕ, ∃ C > 0, ∀ u : ℝ, |u| ^ N * |q u| ≤ C) {T : ℝ} (hT : 0 < T) (k : ℕ) :
    IntegrableOn (fun U : ℝ ↦ |q (U / T)| * (1 + U) ^ k) (Set.Ioi 0) ∧
    Tendsto (fun U : ℝ ↦ |q (U / T)| * (1 + U) ^ k) atTop (𝓝 0) := by
  obtain ⟨C_top, hC_top, hb_top⟩ := hq_dec (k + 3)
  obtain ⟨C_0, hC_0, hb_0⟩ := hq_dec 0
  have hb0' : ∀ u : ℝ, |q u| ≤ C_0 := fun u ↦ by simpa using hb_0 u
  let M_q : ℝ := (2 * (1 + T)) ^ (k + 3) * (C_0 + C_top) + 1
  have hdom : ∀ U : ℝ, 0 ≤ U → |q (U / T)| * (1 + U) ^ k ≤ M_q * (1 + U ^ 2)⁻¹ := by
    intro U hU
    have hpos : 0 < 1 + U ^ 2 := by positivity
    rw [le_mul_inv_iff₀ hpos]
    have h1U : (1 + U) ^ k * (1 + U ^ 2) ≤
        (2 * (1 + T)) ^ (k + 3) * (1 + (U / T) ^ (k + 3)) := by
      have ha : (1 + U) ^ k * (1 + U ^ 2) ≤ 2 * (1 + U) ^ (k + 2) := by
        have : 1 + U ^ 2 ≤ 2 * (1 + U) ^ 2 := by nlinarith
        calc (1 + U) ^ k * (1 + U ^ 2) ≤ (1 + U) ^ k * (2 * (1 + U) ^ 2) := by gcongr
          _ = 2 * (1 + U) ^ (k + 2) := by ring
      have hb : 1 + U ≤ (1 + T) * (1 + U / T) := by
        have : T * (U / T) = U := mul_div_cancel₀ U hT.ne'
        nlinarith [div_nonneg hU hT.le]
      have hc : (1 + U) ^ (k + 2) ≤ (1 + T) ^ (k + 2) * (1 + U / T) ^ (k + 2) :=
        (pow_le_pow_left₀ (by positivity) hb (k + 2)).trans_eq (mul_pow _ _ _)
      have hd : (1 + U / T) ^ (k + 2) ≤ 2 ^ (k + 2) * (1 + (U / T) ^ (k + 3)) := by
        have hu_nn : 0 ≤ U / T := div_nonneg hU hT.le
        rcases le_or_gt (U / T) 1 with hu1 | hu1
        · have h1 := pow_le_pow_left₀ (by positivity) (by linarith : 1 + U / T ≤ 2) (k + 2)
          nlinarith [pow_nonneg hu_nn (k + 3), pow_pos (by norm_num : (0 : ℝ) < 2) (k + 2)]
        · have h1 := pow_le_pow_left₀ (by positivity)
            (by linarith : 1 + U / T ≤ 2 * (U / T)) (k + 2)
          rw [mul_pow] at h1
          have h2 : (U / T) ^ (k + 2) ≤ (U / T) ^ (k + 3) :=
            pow_le_pow_right₀ hu1.le (Nat.le_succ _)
          nlinarith [pow_pos (by norm_num : (0 : ℝ) < 2) (k + 2)]
      have he : 2 * (1 + T) ^ (k + 2) * 2 ^ (k + 2) ≤ (2 * (1 + T)) ^ (k + 3) := by
        rw [mul_pow]
        have hpowT : (1 + T) ^ (k + 2) ≤ (1 + T) ^ (k + 3) := by
          rw [pow_succ (1 + T) (k + 2)]
          nlinarith [pow_pos (by linarith : (0 : ℝ) < 1 + T) (k + 2)]
        have heq : 2 * (1 + T) ^ (k + 2) * (2 : ℝ) ^ (k + 2) =
            (2 : ℝ) ^ (k + 3) * (1 + T) ^ (k + 2) := by
          rw [pow_succ (2 : ℝ) (k + 2)]; ring
        rw [heq]
        exact mul_le_mul_of_nonneg_left hpowT (by positivity)
      calc (1 + U) ^ k * (1 + U ^ 2)
          ≤ 2 * (1 + U) ^ (k + 2) := ha
        _ ≤ 2 * ((1 + T) ^ (k + 2) * (1 + U / T) ^ (k + 2)) := by gcongr
        _ ≤ 2 * ((1 + T) ^ (k + 2) * (2 ^ (k + 2) * (1 + (U / T) ^ (k + 3)))) := by gcongr
        _ = (2 * (1 + T) ^ (k + 2) * 2 ^ (k + 2)) * (1 + (U / T) ^ (k + 3)) := by ring
        _ ≤ (2 * (1 + T)) ^ (k + 3) * (1 + (U / T) ^ (k + 3)) :=
            mul_le_mul_of_nonneg_right he (by positivity)
    have hqt : |q (U / T)| * (1 + (U / T) ^ (k + 3)) ≤ C_0 + C_top := by
      have h1 := hb_top (U / T)
      rw [abs_of_nonneg (div_nonneg hU hT.le)] at h1
      have h2 := hb0' (U / T)
      linarith [show |q (U / T)| * (1 + (U / T) ^ (k + 3)) =
        |q (U / T)| + (U / T) ^ (k + 3) * |q (U / T)| by ring]
    calc |q (U / T)| * (1 + U) ^ k * (1 + U ^ 2)
        = |q (U / T)| * ((1 + U) ^ k * (1 + U ^ 2)) := by ring
      _ ≤ |q (U / T)| * ((2 * (1 + T)) ^ (k + 3) * (1 + (U / T) ^ (k + 3))) := by gcongr
      _ = (2 * (1 + T)) ^ (k + 3) * (|q (U / T)| * (1 + (U / T) ^ (k + 3))) := by ring
      _ ≤ (2 * (1 + T)) ^ (k + 3) * (C_0 + C_top) := by gcongr
      _ ≤ M_q := by dsimp only [M_q]; linarith
  have hint_q : IntegrableOn (fun U : ℝ ↦ |q (U / T)| * (1 + U) ^ k) (Set.Ioi 0) :=
    (integrable_inv_one_add_sq.const_mul M_q).integrableOn.mono'
      ((hq_cont.comp (by fun_prop)).abs.mul (by fun_prop)).aestronglyMeasurable.restrict
      ((ae_restrict_mem measurableSet_Ioi).mono fun U hU ↦ by
        have hU0 : 0 ≤ U := (Set.mem_Ioi.mp hU).le
        rw [Real.norm_of_nonneg (mul_nonneg (abs_nonneg _) (pow_nonneg (by linarith) k))]
        exact hdom U hU0)
  have hlim_q : Tendsto (fun U : ℝ ↦ |q (U / T)| * (1 + U) ^ k) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (by
      have hpow : Tendsto (fun U : ℝ ↦ M_q * (1 + U ^ 2)⁻¹) atTop (𝓝 0) := by
        have h1 : Tendsto (fun U : ℝ ↦ 1 + U ^ 2) atTop atTop :=
          tendsto_atTop_add_const_left atTop 1 (tendsto_pow_atTop (by norm_num))
        simpa using (tendsto_inv_atTop_zero.comp h1).const_mul M_q
      exact hpow)
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with U hU
    rw [Real.norm_of_nonneg (mul_nonneg (abs_nonneg _) (pow_nonneg (by linarith) k))]
    exact hdom U hU
  exact ⟨hint_q, hlim_q⟩

/-- Integration by parts identity `(4.12)` for the truncated shifted ratios time integral. -/
theorem ibp_shift_time_integral {ϑ ν : ℝ} (hrat : ZetaRatiosHypothesis ϑ ν)
    {h : ℕ} {g : ℝ → ℝ} (hg : g = timeWeightPlus h ∨ g = timeWeightMinus h)
    {T : ℝ} (hT : 0 < T) {a b : ℂ} (ha : a.re = eta) (hb : b.re = eta) :
    let z := a + b
    let f : ℝ → ℂ := fun t ↦
      logDeriv riemannZeta ((1 / 2 : ℂ) + a + (t : ℂ) * Complex.I) *
      logDeriv riemannZeta ((1 / 2 : ℂ) + b - (t : ℂ) * Complex.I)
    let M' : ℝ → ℂ := fun t ↦
      vonMangoldtSqDirichletSeries z + (2 * (Real.pi : ℂ)) ^ z *
        ratiosConstantFactor z * (t : ℂ) ^ (-z)
    let E : ℝ → ℂ := fun U ↦
      (∫ t in (0 : ℝ)..U, f t) - ((U : ℂ) * vonMangoldtSqDirichletSeries z +
        (2 * (Real.pi : ℂ)) ^ z * ratiosConstantFactor z * ((U : ℂ) ^ (1 - z) / (1 - z)))
    IntegrableOn (fun t : ℝ ↦ (g (t / T) : ℂ) * f t) (Set.Ioi 0) ∧
    IntegrableOn (fun t : ℝ ↦ (g (t / T) : ℂ) * M' t) (Set.Ioi 0) ∧
    IntegrableOn (fun U : ℝ ↦ ((deriv g (U / T) / T : ℝ) : ℂ) * E U) (Set.Ioi 0) ∧
    (∫ t in Set.Ioi (0 : ℝ), (g (t / T) : ℂ) * f t) -
      (∫ t in Set.Ioi (0 : ℝ), (g (t / T) : ℂ) * M' t) =
      -∫ U in Set.Ioi (0 : ℝ), ((deriv g (U / T) / T : ℝ) : ℂ) * E U := by
  intro z f M' E
  have hadm := isAdmissible_either hg
  obtain ⟨hcont, _, _, hg0, ⟨_, _, _⟩, _, hdec, hdecd⟩ := hadm
  obtain ⟨C_ld, hC_ld, hlogd⟩ := exists_norm_logDeriv_riemannZeta_sigma0_le hrat
  have hz_re : z.re = 2 * eta := by simp [z, ha, hb]; ring
  have h1z_ne : 1 - z ≠ 0 := fun h1 ↦ by
    have hre := congrArg Complex.re h1
    simp [hz_re, eta_def] at hre
    norm_num at hre
  have hf_cont : Continuous f := shift_prod_continuous hrat ha hb
  have hf_bd : ∀ t : ℝ, ‖f t‖ ≤
      C_ld ^ 2 * (Real.log (2 + |a.im + t|)) ^ 2 * (Real.log (2 + |b.im - t|)) ^ 2 := by
    intro t
    dsimp only [f]; rw [norm_mul]
    have h1_eq : (1 / 2 : ℂ) + a + (t : ℂ) * Complex.I =
        (sigma0 : ℂ) + ((a.im + t : ℝ) : ℂ) * Complex.I := by
      apply Complex.ext
      · simp [ha, eta_def, sigma0_eq]; norm_num
      · simp
    have h2_eq : (1 / 2 : ℂ) + b - (t : ℂ) * Complex.I =
        (sigma0 : ℂ) + ((b.im - t : ℝ) : ℂ) * Complex.I := by
      apply Complex.ext
      · simp [hb, eta_def, sigma0_eq]; norm_num
      · simp
    have hb1 := hlogd (a.im + t); rw [← h1_eq] at hb1
    have hb2 := hlogd (b.im - t); rw [← h2_eq] at hb2
    calc ‖logDeriv riemannZeta ((1 / 2 : ℂ) + a + (t : ℂ) * Complex.I)‖ *
          ‖logDeriv riemannZeta ((1 / 2 : ℂ) + b - (t : ℂ) * Complex.I)‖
        ≤ (C_ld * (Real.log (2 + |a.im + t|)) ^ 2) *
            (C_ld * (Real.log (2 + |b.im - t|)) ^ 2) :=
          mul_le_mul hb1 hb2 (norm_nonneg _) (by positivity)
      _ = C_ld ^ 2 * (Real.log (2 + |a.im + t|)) ^ 2 * (Real.log (2 + |b.im - t|)) ^ 2 := by ring
  let K_ab : ℝ := max |a.im| |b.im|
  have hf_poly : ∃ Cf > 0, ∀ t : ℝ, 0 ≤ t → ‖f t‖ ≤ Cf * (1 + t) ^ 4 := by
    refine ⟨C_ld ^ 2 * (2 + K_ab) ^ 4 + 1, by positivity, fun t ht ↦ ?_⟩
    have hlog1 : Real.log (2 + |a.im + t|) ≤ (2 + K_ab) * (1 + t) := by
      have h1 : 2 + |a.im + t| ≤ (2 + K_ab) * (1 + t) := by
        have htri := abs_add_le a.im t
        have hkm : |a.im| ≤ K_ab := le_max_left _ _
        rw [abs_of_nonneg ht] at htri
        nlinarith [abs_nonneg a.im, le_max_left |a.im| |b.im|]
      exact (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith)
    have hlog2 : Real.log (2 + |b.im - t|) ≤ (2 + K_ab) * (1 + t) := by
      have h1 : 2 + |b.im - t| ≤ (2 + K_ab) * (1 + t) := by
        have htri := abs_sub b.im t
        have hkm : |b.im| ≤ K_ab := le_max_right _ _
        rw [abs_of_nonneg ht] at htri
        nlinarith [abs_nonneg b.im, le_max_right |a.im| |b.im|]
      exact (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith)
    have hp1 := pow_le_pow_left₀ (Real.log_nonneg (by linarith [abs_nonneg (a.im + t)])) hlog1 2
    have hp2 := pow_le_pow_left₀ (Real.log_nonneg (by linarith [abs_nonneg (b.im - t)])) hlog2 2
    calc ‖f t‖ ≤ C_ld ^ 2 * (Real.log (2 + |a.im + t|)) ^ 2 * (Real.log (2 + |b.im - t|)) ^ 2 :=
          hf_bd t
      _ ≤ C_ld ^ 2 * ((2 + K_ab) * (1 + t)) ^ 2 * ((2 + K_ab) * (1 + t)) ^ 2 := by gcongr
      _ = (C_ld ^ 2 * (2 + K_ab) ^ 4) * (1 + t) ^ 4 := by ring
      _ ≤ (C_ld ^ 2 * (2 + K_ab) ^ 4 + 1) * (1 + t) ^ 4 := by
          have : 0 ≤ (1 + t) ^ 4 := by positivity
          nlinarith
  obtain ⟨Cf, hCf, hfp⟩ := hf_poly
  have hE_poly : ∃ CE > 0, ∀ U : ℝ, 0 ≤ U → ‖E U‖ ≤ CE * (1 + U) ^ 5 := by
    let CD : ℝ := ‖vonMangoldtSqDirichletSeries z‖
    let CC : ℝ := ‖(2 * (Real.pi : ℂ)) ^ z * ratiosConstantFactor z / (1 - z)‖
    refine ⟨Cf + CD + CC + 1, by positivity, fun U hU ↦ ?_⟩
    have hint_le : ‖∫ t in (0 : ℝ)..U, f t‖ ≤ Cf * (1 + U) ^ 5 := by
      have hmono : ∫ t in (0 : ℝ)..U, ‖f t‖ ≤ ∫ _ in (0 : ℝ)..U, Cf * (1 + U) ^ 4 :=
        intervalIntegral.integral_mono_on hU (hf_cont.norm.intervalIntegrable (μ := volume) 0 U)
          intervalIntegrable_const fun t ht ↦ by
            have ht' : 0 ≤ t ∧ t ≤ U := ht
            have h1t : 0 ≤ 1 + t := by linarith [ht'.1]
            exact (hfp t ht'.1).trans (mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ h1t (by linarith [ht'.2]) 4) hCf.le)
      calc ‖∫ t in (0 : ℝ)..U, f t‖
          ≤ ∫ t in (0 : ℝ)..U, ‖f t‖ :=
            intervalIntegral.norm_integral_le_integral_norm hU
        _ ≤ ∫ _ in (0 : ℝ)..U, Cf * (1 + U) ^ 4 := hmono
        _ = (U - 0) * (Cf * (1 + U) ^ 4) := by rw [intervalIntegral.integral_const, smul_eq_mul]
        _ ≤ (1 + U) * (Cf * (1 + U) ^ 4) :=
            mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ = Cf * (1 + U) ^ 5 := by ring
    have hM_le : ‖(U : ℂ) * vonMangoldtSqDirichletSeries z +
        (2 * (Real.pi : ℂ)) ^ z * ratiosConstantFactor z *
        ((U : ℂ) ^ (1 - z) / (1 - z))‖ ≤ (CD + CC) * (1 + U) ^ 5 := by
      have h1 : ‖(U : ℂ) * vonMangoldtSqDirichletSeries z‖ ≤ CD * (1 + U) ^ 5 := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hU]
        have hU5 : U ≤ (1 + U) ^ 5 := by
          nlinarith [pow_nonneg hU 2, pow_nonneg hU 3, pow_nonneg hU 4]
        exact (mul_le_mul_of_nonneg_right hU5 (norm_nonneg _)).trans_eq (mul_comm _ _)
      have h2 : ‖(2 * (Real.pi : ℂ)) ^ z * ratiosConstantFactor z *
          ((U : ℂ) ^ (1 - z) / (1 - z))‖ ≤ CC * (1 + U) ^ 5 := by
        rw [show (2 * (Real.pi : ℂ)) ^ z * ratiosConstantFactor z *
            ((U : ℂ) ^ (1 - z) / (1 - z)) =
            ((2 * (Real.pi : ℂ)) ^ z * ratiosConstantFactor z / (1 - z)) * (U : ℂ) ^ (1 - z) by
              ring, norm_mul]
        have hup : ‖(U : ℂ) ^ (1 - z)‖ ≤ (1 + U) ^ 5 := by
          rcases eq_or_lt_of_le hU with rfl | hU_pos
          · rw [Complex.ofReal_zero, Complex.zero_cpow h1z_ne, norm_zero]; positivity
          · rw [Complex.norm_cpow_eq_rpow_re_of_pos hU_pos]
            have hre1 : (1 - z).re = 7 / 8 := by simp [hz_re, eta_def]; ring
            rw [hre1]
            calc U ^ (7 / 8 : ℝ) ≤ (1 + U) ^ (7 / 8 : ℝ) :=
                  Real.rpow_le_rpow hU (by linarith) (by norm_num)
              _ ≤ (1 + U) ^ (5 : ℝ) :=
                  Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
              _ = (1 + U) ^ 5 := Real.rpow_natCast _ 5
        exact mul_le_mul_of_nonneg_left hup (norm_nonneg _)
      exact (norm_add_le _ _).trans (by linarith)
    calc ‖E U‖ ≤ ‖∫ t in (0 : ℝ)..U, f t‖ +
          ‖(U : ℂ) * vonMangoldtSqDirichletSeries z +
            (2 * (Real.pi : ℂ)) ^ z * ratiosConstantFactor z *
            ((U : ℂ) ^ (1 - z) / (1 - z))‖ := norm_sub_le _ _
      _ ≤ (Cf + CD + CC + 1) * (1 + U) ^ 5 := by
          have : 0 ≤ (1 + U) ^ 5 := by positivity
          nlinarith
  obtain ⟨CE, hCE, hEp⟩ := hE_poly
  obtain ⟨hint_g4, _⟩ := schwartz_poly_integrableOn_and_tendsto hcont.continuous hdec hT 4
  obtain ⟨hint_dg5, _⟩ :=
    schwartz_poly_integrableOn_and_tendsto (hcont.continuous_deriv (by simp)) hdecd hT 5
  obtain ⟨_, hlim_g5⟩ := schwartz_poly_integrableOn_and_tendsto hcont.continuous hdec hT 5
  have hint_gf : IntegrableOn (fun t : ℝ ↦ (g (t / T) : ℂ) * f t) (Set.Ioi 0) :=
    (hint_g4.const_mul Cf).mono'
      (((Complex.continuous_ofReal.comp (hcont.continuous.comp (by fun_prop))).mul
        hf_cont).aestronglyMeasurable.restrict)
      ((ae_restrict_mem measurableSet_Ioi).mono fun t ht ↦ by
        rw [norm_mul, Complex.norm_real]
        exact (mul_le_mul_of_nonneg_left (hfp t (Set.mem_Ioi.mp ht).le) (abs_nonneg _)).trans_eq
          (by ring))
  have hint_gM' : IntegrableOn (fun t : ℝ ↦ (g (t / T) : ℂ) * M' t) (Set.Ioi 0) := by
    let CM : ℝ := ‖vonMangoldtSqDirichletSeries z‖ +
      ‖(2 * (Real.pi : ℂ)) ^ z * ratiosConstantFactor z‖
    have h_meas : AEStronglyMeasurable (fun t : ℝ ↦ (g (t / T) : ℂ) * M' t)
        (volume.restrict (Set.Ioi 0)) := by
      refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
      refine
        (Complex.continuous_ofReal.comp (hcont.continuous.comp (by fun_prop))).continuousOn.mul ?_
      refine continuousOn_const.add (continuousOn_const.mul ?_)
      refine ContinuousOn.cpow_const continuous_ofReal.continuousOn fun t ht ↦ ?_
      exact Or.inl (by simp only [ofReal_re]; exact Set.mem_Ioi.mp ht)
    have h_dom0 : IntegrableOn (fun t : ℝ ↦ CM * t ^ (-1 / 8 : ℝ)) (Set.Ioc 0 1) :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
        ((intervalIntegral.intervalIntegrable_rpow' (by norm_num : (-1 : ℝ) < -1 / 8)).const_mul CM)
    have h_dom1 : IntegrableOn (fun t : ℝ ↦ CM * (|g (t / T)| * (1 + t) ^ 4)) (Set.Ioi 1) :=
      (hint_g4.mono_set (Set.Ioi_subset_Ioi zero_le_one)).const_mul CM
    obtain ⟨Cg0, _, hbg0⟩ := hdec 0
    have hbg0' : ∀ u : ℝ, |g u| ≤ max Cg0 1 := fun u ↦
      (by simpa using hbg0 u : |g u| ≤ Cg0).trans (le_max_left _ _)
    have hint_01 : IntegrableOn (fun t : ℝ ↦ (g (t / T) : ℂ) * M' t) (Set.Ioc 0 1) := by
      refine (h_dom0.const_mul (max Cg0 1)).mono' (h_meas.mono_set Set.Ioc_subset_Ioi_self)
        ((ae_restrict_mem measurableSet_Ioc).mono fun t ht ↦ ?_)
      rw [norm_mul, Complex.norm_real]
      have hM_le : ‖M' t‖ ≤ CM * t ^ (-1 / 8 : ℝ) := by
        dsimp only [M', CM]
        have h1 : 1 ≤ t ^ (-1 / 8 : ℝ) :=
          Real.one_le_rpow_of_pos_of_le_one_of_nonpos ht.1 ht.2 (by norm_num)
        have h2 : ‖(t : ℂ) ^ (-z)‖ = t ^ (-1 / 8 : ℝ) := by
          rw [Complex.norm_cpow_eq_rpow_re_of_pos ht.1]
          have : (-z).re = -1 / 8 := by simp [hz_re, eta_def]; ring
          rw [this]
        calc ‖vonMangoldtSqDirichletSeries z + (2 * (Real.pi : ℂ)) ^ z *
              ratiosConstantFactor z * (t : ℂ) ^ (-z)‖
            ≤ ‖vonMangoldtSqDirichletSeries z‖ +
              ‖(2 * (Real.pi : ℂ)) ^ z * ratiosConstantFactor z‖ * ‖(t : ℂ) ^ (-z)‖ := by
                rw [← norm_mul]; exact norm_add_le _ _
          _ ≤ ‖vonMangoldtSqDirichletSeries z‖ * t ^ (-1 / 8 : ℝ) +
              ‖(2 * (Real.pi : ℂ)) ^ z * ratiosConstantFactor z‖ * t ^ (-1 / 8 : ℝ) := by
                rw [h2]; nlinarith [norm_nonneg (vonMangoldtSqDirichletSeries z)]
          _ = CM * t ^ (-1 / 8 : ℝ) := by ring
      exact (mul_le_mul (hbg0' _) hM_le (norm_nonneg _) (by positivity)).trans_eq (by ring)
    have hint_1inf : IntegrableOn (fun t : ℝ ↦ (g (t / T) : ℂ) * M' t) (Set.Ioi 1) := by
      refine h_dom1.mono' (h_meas.mono_set (Set.Ioi_subset_Ioi zero_le_one))
        ((ae_restrict_mem measurableSet_Ioi).mono fun t ht ↦ ?_)
      have ht1 : 1 < t := Set.mem_Ioi.mp ht
      rw [norm_mul, Complex.norm_real]
      have hM_le : ‖M' t‖ ≤ CM * (1 + t) ^ 4 := by
        dsimp only [M', CM]
        have h1 : 1 ≤ (1 + t) ^ 4 := by
          have : 1 ≤ 1 + t := by linarith
          exact one_le_pow₀ this
        have h2 : ‖(t : ℂ) ^ (-z)‖ ≤ 1 := by
          rw [Complex.norm_cpow_eq_rpow_re_of_pos (zero_lt_one.trans ht1)]
          have : (-z).re = -1 / 8 := by simp [hz_re, eta_def]; ring
          rw [this]
          exact Real.rpow_le_one_of_one_le_of_nonpos ht1.le (by norm_num)
        calc ‖vonMangoldtSqDirichletSeries z + (2 * (Real.pi : ℂ)) ^ z *
              ratiosConstantFactor z * (t : ℂ) ^ (-z)‖
            ≤ ‖vonMangoldtSqDirichletSeries z‖ +
              ‖(2 * (Real.pi : ℂ)) ^ z * ratiosConstantFactor z‖ * ‖(t : ℂ) ^ (-z)‖ := by
                rw [← norm_mul]; exact norm_add_le _ _
          _ ≤ ‖vonMangoldtSqDirichletSeries z‖ * (1 + t) ^ 4 +
              ‖(2 * (Real.pi : ℂ)) ^ z * ratiosConstantFactor z‖ * (1 + t) ^ 4 := by
                have ha := le_mul_of_one_le_right (norm_nonneg (vonMangoldtSqDirichletSeries z)) h1
                have hb := mul_le_mul h2 h1 (by positivity) (by positivity)
                have hc := mul_le_mul_of_nonneg_left hb
                  (norm_nonneg ((2 * (Real.pi : ℂ)) ^ z * ratiosConstantFactor z))
                linarith
          _ = CM * (1 + t) ^ 4 := by ring
      exact (mul_le_mul_of_nonneg_left hM_le (abs_nonneg _)).trans_eq (by ring)
    exact (Set.Ioc_union_Ioi_eq_Ioi (zero_le_one' ℝ)) ▸ hint_01.union hint_1inf
  have hint_dgE : IntegrableOn (fun U : ℝ ↦ ((deriv g (U / T) / T : ℝ) : ℂ) * E U) (Set.Ioi 0) := by
    have hE_cont : ContinuousOn E (Set.Ioi 0) := by
      refine ((intervalIntegral.continuous_primitive
        (fun a b ↦ hf_cont.intervalIntegrable a b) 0).continuousOn).sub ?_
      refine
        ((Complex.continuous_ofReal.comp continuous_id).continuousOn.mul continuousOn_const).add
        ?_
      refine continuousOn_const.mul
        ((ContinuousOn.cpow_const continuous_ofReal.continuousOn fun U hU ↦ ?_).div_const _)
      exact Or.inl (by simp only [ofReal_re]; exact Set.mem_Ioi.mp hU)
    have h_meas_dgE : AEStronglyMeasurable
        (fun U : ℝ ↦ ((deriv g (U / T) / T : ℝ) : ℂ) * E U) (volume.restrict (Set.Ioi 0)) := by
      refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
      have hd_cont : Continuous (fun U : ℝ ↦ ((deriv g (U / T) / T : ℝ) : ℂ)) :=
        Complex.continuous_ofReal.comp
          (((hcont.continuous_deriv (by simp)).comp (continuous_id.div_const T)).div_const T)
      exact hd_cont.continuousOn.mul hE_cont
    refine (hint_dg5.const_mul (CE / T)).mono' h_meas_dgE
      ((ae_restrict_mem measurableSet_Ioi).mono fun U hU ↦ ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_pos hT]
    have h1 := mul_le_mul_of_nonneg_left (hEp U (Set.mem_Ioi.mp hU).le)
      (div_nonneg (abs_nonneg (deriv g (U / T))) hT.le)
    exact h1.trans_eq (by ring)
  have hu_deriv : ∀ U ∈ Set.Ioi (0 : ℝ),
      HasDerivAt (fun x : ℝ ↦ (g (x / T) : ℂ)) ((deriv g (U / T) / T : ℝ) : ℂ) U := by
    intro U _
    have hdiv : HasDerivAt (fun x : ℝ ↦ x / T) T⁻¹ U := by
      simpa only [one_div, id_eq] using (hasDerivAt_id U).div_const T
    have h1 : HasDerivAt (fun x : ℝ ↦ g (x / T)) (deriv g (U / T) * T⁻¹) U :=
      ((hcont.differentiable (by simp)).differentiableAt.hasDerivAt).comp U hdiv
    simpa only [div_eq_mul_inv] using h1.ofReal_comp
  have hv_deriv : ∀ U ∈ Set.Ioi (0 : ℝ), HasDerivAt E (f U - M' U) U := by
    intro U hU
    have hU_pos : 0 < U := Set.mem_Ioi.mp hU
    have h1 : HasDerivAt (fun x : ℝ ↦ ∫ t in (0 : ℝ)..x, f t) (f U) U :=
      intervalIntegral.integral_hasDerivAt_right (hf_cont.intervalIntegrable 0 U)
        (hf_cont.stronglyMeasurableAtFilter _ _) hf_cont.continuousAt
    have h2 : HasDerivAt (fun x : ℝ ↦ (x : ℂ) * vonMangoldtSqDirichletSeries z)
        (vonMangoldtSqDirichletSeries z) U := by
      simpa using ((hasDerivAt_id U).ofReal_comp).mul_const (vonMangoldtSqDirichletSeries z)
    have h3 : HasDerivAt (fun x : ℝ ↦ (x : ℂ) ^ (1 - z) / (1 - z)) ((U : ℂ) ^ (-z)) U := by
      have hcp : HasDerivAt (fun w : ℂ ↦ w ^ (1 - z)) ((1 - z) * (U : ℂ) ^ ((1 - z) - 1)) (U : ℂ) :=
        (Complex.hasStrictDerivAt_cpow_const (c := 1 - z)
          (Or.inl (by simp only [ofReal_re]; exact hU_pos))).hasDerivAt
      have hcp' := (hcp.comp_ofReal).div_const (1 - z)
      rw [mul_div_cancel_left₀ _ h1z_ne, show (1 - z) - 1 = -z by ring] at hcp'
      exact hcp'
    exact h1.sub (h2.add (h3.const_mul _))
  have ht0 : Tendsto (fun U : ℝ ↦ (g (U / T) : ℂ) * E U) (𝓝[>] 0) (𝓝 0) := by
    have hu0 : Tendsto (fun U : ℝ ↦ (g (U / T) : ℂ)) (𝓝[>] 0) (𝓝 0) := by
      have h1 : Tendsto (fun U : ℝ ↦ g (U / T)) (𝓝[>] 0) (𝓝 (g (0 / T))) :=
        (hcont.continuous.comp (by fun_prop)).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      rw [zero_div, hg0] at h1
      exact Complex.continuous_ofReal.continuousAt.tendsto.comp h1
    have hv0 : Tendsto E (𝓝[>] 0) (𝓝 0) := by
      have h1 : Tendsto (fun U : ℝ ↦ ∫ t in (0 : ℝ)..U, f t) (𝓝[>] 0) (𝓝 0) := by
        have hcont_p : Continuous (fun U : ℝ ↦ ∫ t in (0 : ℝ)..U, f t) :=
          intervalIntegral.continuous_primitive (fun a b ↦ hf_cont.intervalIntegrable a b) 0
        have hlim := (hcont_p.continuousAt (x := (0 : ℝ))).tendsto
        rw [intervalIntegral.integral_same] at hlim
        exact hlim.mono_left nhdsWithin_le_nhds
      have h2 : Tendsto (fun U : ℝ ↦ (U : ℂ) * vonMangoldtSqDirichletSeries z) (𝓝[>] 0) (𝓝 0) := by
        have hlim : Tendsto (fun U : ℝ ↦ (U : ℂ) * vonMangoldtSqDirichletSeries z) (𝓝 0)
            (𝓝 (((0 : ℝ) : ℂ) * vonMangoldtSqDirichletSeries z)) :=
          ((Complex.continuous_ofReal.mul continuous_const).continuousAt (x := (0 : ℝ))).tendsto
        rw [Complex.ofReal_zero, zero_mul] at hlim
        exact hlim.mono_left nhdsWithin_le_nhds
      have h3 : Tendsto (fun U : ℝ ↦ (U : ℂ) ^ (1 - z)) (𝓝[>] 0) (𝓝 0) := by
        refine squeeze_zero_norm' ?_ (by
          have hp : Tendsto (fun U : ℝ ↦ U ^ (7 / 8 : ℝ)) (𝓝[>] 0) (𝓝 0) := by
            simpa [Real.zero_rpow (by norm_num : (7 / 8 : ℝ) ≠ 0)] using
              ((continuousAt_rpow_const 0 (7 / 8 : ℝ) (Or.inr (by norm_num))).tendsto.mono_left
                nhdsWithin_le_nhds)
          exact hp)
        filter_upwards [self_mem_nhdsWithin] with U hU
        rw [Complex.norm_cpow_eq_rpow_re_of_pos (Set.mem_Ioi.mp hU)]
        have : (1 - z).re = 7 / 8 := by simp [hz_re, eta_def]; ring
        rw [this]
      simpa using h1.sub (h2.add ((h3.div_const (1 - z)).const_mul _))
    simpa using hu0.mul hv0
  have ht_inf : Tendsto (fun U : ℝ ↦ (g (U / T) : ℂ) * E U) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (by simpa using hlim_g5.const_mul CE)
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with U hU
    rw [norm_mul, Complex.norm_real]
    exact (mul_le_mul_of_nonneg_left (hEp U hU) (abs_nonneg _)).trans_eq (by ring)
  have hsub_int : (∫ t in Set.Ioi (0 : ℝ), (g (t / T) : ℂ) * f t) -
      (∫ t in Set.Ioi (0 : ℝ), (g (t / T) : ℂ) * M' t) =
      ∫ t in Set.Ioi (0 : ℝ), (g (t / T) : ℂ) * (f t - M' t) := by
    rw [← MeasureTheory.integral_sub hint_gf hint_gM']
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by ring
  have hprod_int : IntegrableOn (fun t : ℝ ↦ (g (t / T) : ℂ) * (f t - M' t)) (Set.Ioi 0) := by
    refine (hint_gf.sub hint_gM').congr_fun ?_ measurableSet_Ioi
    intro t _
    exact (mul_sub (g (t / T) : ℂ) (f t) (M' t)).symm
  have hibp := MeasureTheory.integral_Ioi_mul_deriv_eq_deriv_mul hu_deriv hv_deriv
    hprod_int hint_dgE ht0 ht_inf
  refine ⟨hint_gf, hint_gM', hint_dgE, ?_⟩
  rw [hsub_int, hibp]; ring

private lemma integrableOn_abs_deriv_timeWeight_mul_rpow {h : ℕ} {g : ℝ → ℝ}
    (hg : g = timeWeightPlus h ∨ g = timeWeightMinus h) {s : ℝ} (hs : 0 < s) :
    IntegrableOn (fun v : ℝ ↦ |deriv g v| * v ^ s) (Set.Ioi 0) := by
  obtain ⟨hcont, _, _, _, _, _, _, hdecd⟩ := isAdmissible_either hg
  let N : ℕ := Nat.ceil s + 3
  obtain ⟨CN, _, hbN⟩ := hdecd N
  obtain ⟨C0, _, hb0⟩ := hdecd 0
  have hb0' : ∀ v : ℝ, |deriv g v| ≤ C0 := fun v ↦ by simpa using hb0 v
  have hcont_rpow : Continuous (fun v : ℝ ↦ v ^ s) :=
    continuous_id.rpow_const fun _ ↦ Or.inr hs.le
  refine (integrable_inv_one_add_sq.const_mul (2 * (C0 + CN) + 1)).integrableOn.mono'
    ((hcont.continuous_deriv (by simp)).abs.mul hcont_rpow).aestronglyMeasurable.restrict ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
  have hv_pos : 0 < v := Set.mem_Ioi.mp hv
  have hpos : 0 < 1 + v ^ 2 := by positivity
  rw [Real.norm_of_nonneg (mul_nonneg (abs_nonneg _) (Real.rpow_nonneg hv_pos.le s)),
    le_mul_inv_iff₀ hpos]
  have h1 : v ^ s * (1 + v ^ 2) ≤ 2 * (1 + v ^ (N : ℝ)) := by
    have hp1 : v ^ s ≤ 1 + v ^ (N : ℝ) := by
      rcases le_or_gt v 1 with hv1 | hv1
      · linarith [Real.rpow_le_one hv_pos.le hv1 hs.le, Real.rpow_nonneg hv_pos.le (N : ℝ)]
      · have : s ≤ (N : ℝ) := by
          have := Nat.le_ceil s; dsimp only [N]; push_cast; linarith
        linarith [Real.rpow_le_rpow_of_exponent_le hv1.le this]
    have hp2 : v ^ s * v ^ 2 ≤ 1 + v ^ (N : ℝ) := by
      rw [show v ^ (2 : ℕ) = v ^ (2 : ℝ) by norm_cast, ← Real.rpow_add hv_pos]
      rcases le_or_gt v 1 with hv1 | hv1
      · linarith [Real.rpow_le_one hv_pos.le hv1 (by linarith : 0 ≤ s + 2),
          Real.rpow_nonneg hv_pos.le (N : ℝ)]
      · have : s + 2 ≤ (N : ℝ) := by
          have := Nat.le_ceil s; dsimp only [N]; push_cast; linarith
        linarith [Real.rpow_le_rpow_of_exponent_le hv1.le this]
    linarith [show v ^ s * (1 + v ^ 2) = v ^ s + v ^ s * v ^ 2 by ring]
  have hN_eq : v ^ (N : ℝ) = |v| ^ N := by rw [abs_of_pos hv_pos, Real.rpow_natCast]
  calc |deriv g v| * v ^ s * (1 + v ^ 2)
      = |deriv g v| * (v ^ s * (1 + v ^ 2)) := by ring
    _ ≤ |deriv g v| * (2 * (1 + |v| ^ N)) := by rw [← hN_eq]; gcongr
    _ = 2 * (|deriv g v| + |v| ^ N * |deriv g v|) := by ring
    _ ≤ 2 * (C0 + CN) :=
        mul_le_mul_of_nonneg_left (add_le_add (hb0' v) (hbN v)) (by norm_num)
    _ ≤ 2 * (C0 + CN) + 1 := by linarith

private lemma summable_vonMangoldt_sq_rpow :
    Summable (fun n : ℕ ↦ Λ n ^ 2 * ((n : ℝ) ^ (-(9 / 8 : ℝ)))) := by
  have h0 : Summable (fun n : ℕ ↦ 1024 * ((n : ℝ) ^ (-(17 / 16 : ℝ)))) :=
    (Real.summable_nat_rpow.mpr (by norm_num : (-(17 / 16 : ℝ)) < -1)).mul_left 1024
  refine h0.of_nonneg_of_le (fun _ ↦ by positivity) fun n ↦ ?_
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    have hΛ_le : Λ n ≤ Real.log n := ArithmeticFunction.vonMangoldt_le_log
    have hlog_le : Real.log n ≤ 32 * (n : ℝ) ^ (1 / 32 : ℝ) := by
      have h1 := Real.log_le_rpow_div hn_pos.le (by norm_num : (0 : ℝ) < 1 / 32)
      rw [div_eq_mul_inv, show (1 / 32 : ℝ)⁻¹ = 32 by norm_num] at h1
      exact h1.trans_eq (mul_comm _ _)
    have hsq : Λ n ^ 2 ≤ 1024 * (n : ℝ) ^ (1 / 16 : ℝ) := by
      have h1 := pow_le_pow_left₀ ArithmeticFunction.vonMangoldt_nonneg (hΛ_le.trans hlog_le) 2
      rw [mul_pow, ← Real.rpow_natCast ((n : ℝ) ^ (1 / 32 : ℝ)) 2,
        ← Real.rpow_mul hn_pos.le] at h1
      norm_num at h1 ⊢; exact h1
    calc Λ n ^ 2 * (n : ℝ) ^ (-(9 / 8 : ℝ))
        ≤ (1024 * (n : ℝ) ^ (1 / 16 : ℝ)) * (n : ℝ) ^ (-(9 / 8 : ℝ)) :=
          mul_le_mul_of_nonneg_right hsq (Real.rpow_nonneg hn_pos.le _)
      _ = 1024 * ((n : ℝ) ^ (1 / 16 : ℝ) * (n : ℝ) ^ (-(9 / 8 : ℝ))) := by ring
      _ = 1024 * (n : ℝ) ^ (-(17 / 16 : ℝ)) := by
          rw [← Real.rpow_add hn_pos]; congr 1; ring_nf

private noncomputable def shiftIntegrand (a b : ℂ) (t : ℝ) : ℂ :=
  logDeriv riemannZeta ((1 / 2 : ℂ) + a + (t : ℂ) * Complex.I) *
  logDeriv riemannZeta ((1 / 2 : ℂ) + b - (t : ℂ) * Complex.I)

private noncomputable def shiftError (a b : ℂ) (U : ℝ) : ℂ :=
  (∫ t in (0 : ℝ)..U, shiftIntegrand a b t) -
    ((U : ℂ) * vonMangoldtSqDirichletSeries (a + b) +
      (2 * (Real.pi : ℂ)) ^ (a + b) * ratiosConstantFactor (a + b) *
        ((U : ℂ) ^ (1 - (a + b)) / (1 - (a + b))))

private lemma norm_E_small_time_le {C_zeta CC As : ℝ}
    (hlogd : ∀ v : ℝ, ‖logDeriv riemannZeta ((sigma0 : ℂ) + (v : ℂ) * Complex.I)‖ ≤
      C_zeta * (Real.log (2 + |v|)) ^ 2)
    (hC_bd : ∀ z : ℂ, z.re = 2 * eta →
      ‖ratiosConstantFactor z‖ ≤ CC * (1 + |z.im|) ^ As)
    (hC_zeta : 0 < C_zeta) (hCC : 0 < CC)
    {U₀ K : ℝ} (hU₀_pos : 0 < U₀) (hK_nn : 0 ≤ K)
    {a b : ℂ} (ha : a.re = eta) (hb : b.re = eta) (ha_im : |a.im| ≤ K) (hb_im : |b.im| ≤ K)
    {U : ℝ} (hU_pos : 0 < U) (hU_le : U ≤ U₀) :
    let CD : ℝ := ∑' n : ℕ, Λ n ^ 2 * ((n : ℝ) ^ (-(9 / 8 : ℝ)))
    ‖shiftError a b U‖ ≤ C_zeta ^ 2 * 16 ^ 4 * U * (Real.log (2 + U₀ + K)) ^ 4 +
      CD * U + ((2 * Real.pi) ^ (1 / 8 : ℝ) * CC * (8 / 7)) *
        (1 + |a.im + b.im|) ^ As * U ^ (7 / 8 : ℝ) := by
  intro CD
  set z : ℂ := a + b
  have hz_re : z.re = 2 * eta := by simp [z, ha, hb]; ring
  have h1z_norm : (7 / 8 : ℝ) ≤ ‖1 - z‖ := by
    have hre : (1 - z).re = 7 / 8 := by simp [hz_re, eta_def]; ring
    linarith [Complex.re_le_norm (1 - z)]
  have h1 : ‖∫ t in (0 : ℝ)..U, shiftIntegrand a b t‖ ≤
      C_zeta ^ 2 * 16 ^ 4 * U * (Real.log (2 + U₀ + K)) ^ 4 := by
    have hft_bd : ∀ t ∈ Set.uIoc 0 U,
        ‖shiftIntegrand a b t‖ ≤ C_zeta ^ 2 * 16 ^ 4 * (Real.log (2 + U₀ + K)) ^ 4 := by
      intro t ht
      rw [Set.uIoc_of_le hU_pos.le] at ht
      dsimp only [shiftIntegrand]; rw [norm_mul]
      have h1_eq : (1 / 2 : ℂ) + a + (t : ℂ) * Complex.I =
          (sigma0 : ℂ) + ((a.im + t : ℝ) : ℂ) * Complex.I := by
        apply Complex.ext
        · simp only [add_re, div_ofNat_re, one_re, mul_re, ofReal_re, I_re, mul_zero,
            ofReal_im, I_im, mul_one, sub_self, add_zero, sigma0_eq, ha, eta_def]
          norm_num
        · simp
      have h2_eq : (1 / 2 : ℂ) + b - (t : ℂ) * Complex.I =
          (sigma0 : ℂ) + ((b.im - t : ℝ) : ℂ) * Complex.I := by
        apply Complex.ext
        · simp only [sub_re, add_re, div_ofNat_re, one_re, mul_re, ofReal_re, I_re, mul_zero,
            ofReal_im, I_im, mul_one, sub_self, add_zero, sigma0_eq, hb, eta_def]
          norm_num
        · simp
      have hb1 := hlogd (a.im + t); rw [← h1_eq] at hb1
      have hb2 := hlogd (b.im - t); rw [← h2_eq] at hb2
      have hlog_a : Real.log (2 + |a.im + t|) ≤ 16 * Real.log (2 + U₀ + K) := by
        have hsum : 2 + |a.im + t| ≤ (2 + U₀ + K) ^ 16 := by
          have hle : 2 + |a.im + t| ≤ 2 + U₀ + K := by
            have htri := abs_add_le a.im t
            rw [abs_of_pos ht.1] at htri
            linarith [ht.2]
          have hge1 : 1 ≤ 2 + U₀ + K := by linarith
          calc 2 + |a.im + t| ≤ (2 + U₀ + K) ^ 1 := by simpa using hle
            _ ≤ (2 + U₀ + K) ^ 16 := pow_le_pow_right₀ hge1 (by norm_num)
        exact (Real.log_le_log (by positivity) hsum).trans_eq (by rw [Real.log_pow]; norm_num)
      have hlog_b : Real.log (2 + |b.im - t|) ≤ 16 * Real.log (2 + U₀ + K) := by
        have hsum : 2 + |b.im - t| ≤ (2 + U₀ + K) ^ 16 := by
          have hle : 2 + |b.im - t| ≤ 2 + U₀ + K := by
            have htri := abs_sub b.im t
            rw [abs_of_pos ht.1] at htri
            linarith [ht.2]
          have hge1 : 1 ≤ 2 + U₀ + K := by linarith
          calc 2 + |b.im - t| ≤ (2 + U₀ + K) ^ 1 := by simpa using hle
            _ ≤ (2 + U₀ + K) ^ 16 := pow_le_pow_right₀ hge1 (by norm_num)
        exact (Real.log_le_log (by positivity) hsum).trans_eq (by rw [Real.log_pow]; norm_num)
      have hp1 := pow_le_pow_left₀ (Real.log_nonneg (by linarith [abs_nonneg (a.im + t)])) hlog_a 2
      have hp2 := pow_le_pow_left₀ (Real.log_nonneg (by linarith [abs_nonneg (b.im - t)])) hlog_b 2
      calc ‖logDeriv riemannZeta ((1 / 2 : ℂ) + a + (t : ℂ) * Complex.I)‖ *
            ‖logDeriv riemannZeta ((1 / 2 : ℂ) + b - (t : ℂ) * Complex.I)‖
          ≤ (C_zeta * (Real.log (2 + |a.im + t|)) ^ 2) *
              (C_zeta * (Real.log (2 + |b.im - t|)) ^ 2) :=
            mul_le_mul hb1 hb2 (norm_nonneg _) (by positivity)
        _ ≤ (C_zeta * (16 * Real.log (2 + U₀ + K)) ^ 2) *
              (C_zeta * (16 * Real.log (2 + U₀ + K)) ^ 2) := by gcongr
        _ = C_zeta ^ 2 * 16 ^ 4 * (Real.log (2 + U₀ + K)) ^ 4 := by ring
    calc ‖∫ t in (0 : ℝ)..U, shiftIntegrand a b t‖
        ≤ (C_zeta ^ 2 * 16 ^ 4 * (Real.log (2 + U₀ + K)) ^ 4) * |U - 0| :=
          intervalIntegral.norm_integral_le_of_norm_le_const hft_bd
      _ = C_zeta ^ 2 * 16 ^ 4 * U * (Real.log (2 + U₀ + K)) ^ 4 := by
          rw [sub_zero, abs_of_pos hU_pos]; ring
  have h2 : ‖(U : ℂ) * vonMangoldtSqDirichletSeries z‖ ≤ CD * U := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hU_pos.le, mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ hU_pos.le
    rw [vonMangoldtSqDirichletSeries_def]
    have hterm_bd : ∀ n : ℕ, ‖((Λ n : ℂ) ^ 2) * (n : ℂ) ^ (-1 - z)‖ ≤
        Λ n ^ 2 * ((n : ℝ) ^ (-(9 / 8 : ℝ))) := by
      intro n
      rcases eq_or_ne n 0 with rfl | hn
      · have hzc : (0 : ℂ) ^ (-1 - z) = 0 := Complex.zero_cpow (by
          intro h1; have hre1 := congrArg Complex.re h1
          simp [hz_re, eta_def] at hre1; norm_num at hre1)
        simp [hzc]
      · have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
        rw [norm_mul, norm_pow, Complex.norm_real,
          Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg,
          show (n : ℂ) = ((n : ℝ) : ℂ) by simp,
          Complex.norm_cpow_eq_rpow_re_of_pos hn_pos, sub_re, neg_re, one_re, hz_re, eta_def]
        norm_num
    have hsumm_n : Summable (fun n : ℕ ↦ ‖((Λ n : ℂ) ^ 2) * (n : ℂ) ^ (-1 - z)‖) :=
      summable_vonMangoldt_sq_rpow.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm_bd
    exact (norm_tsum_le_tsum_norm hsumm_n).trans
      (hsumm_n.tsum_le_tsum hterm_bd summable_vonMangoldt_sq_rpow)
  have h3 : ‖(2 * (Real.pi : ℂ)) ^ z * ratiosConstantFactor z *
      ((U : ℂ) ^ (1 - z) / (1 - z))‖ ≤
      ((2 * Real.pi) ^ (1 / 8 : ℝ) * CC * (8 / 7)) *
        (1 + |a.im + b.im|) ^ As * U ^ (7 / 8 : ℝ) := by
    rw [norm_mul, norm_mul, norm_div]
    have hpi : ‖(2 * (Real.pi : ℂ)) ^ z‖ = (2 * Real.pi) ^ (1 / 8 : ℝ) := by
      have : (2 * (Real.pi : ℂ)) = (((2 * Real.pi : ℝ)) : ℂ) := by push_cast; ring
      rw [this, Complex.norm_cpow_eq_rpow_re_of_pos (by positivity)]
      have : z.re = 1 / 8 := by linarith [hz_re, eta_def]
      rw [this]
    have hC := hC_bd z hz_re
    have zim : z.im = a.im + b.im := by simp [z]
    rw [zim] at hC
    have hUp : ‖(U : ℂ) ^ (1 - z)‖ = U ^ (7 / 8 : ℝ) := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hU_pos]
      have : (1 - z).re = 7 / 8 := by simp [hz_re, eta_def]; ring
      rw [this]
    have hdiv_le : U ^ (7 / 8 : ℝ) / ‖1 - z‖ ≤ (8 / 7 : ℝ) * U ^ (7 / 8 : ℝ) := by
      rw [div_le_iff₀ (by linarith)]
      nlinarith [Real.rpow_nonneg hU_pos.le (7 / 8 : ℝ)]
    calc ‖(2 * (Real.pi : ℂ)) ^ z‖ * ‖ratiosConstantFactor z‖ *
          (‖(U : ℂ) ^ (1 - z)‖ / ‖1 - z‖)
        ≤ (2 * Real.pi) ^ (1 / 8 : ℝ) * (CC * (1 + |a.im + b.im|) ^ As) *
            ((8 / 7 : ℝ) * U ^ (7 / 8 : ℝ)) := by
          rw [hpi, hUp]; gcongr
      _ = ((2 * Real.pi) ^ (1 / 8 : ℝ) * CC * (8 / 7)) *
            (1 + |a.im + b.im|) ^ As * U ^ (7 / 8 : ℝ) := by ring
  have hnorm_sum : ‖(U : ℂ) * vonMangoldtSqDirichletSeries z +
      (2 * (Real.pi : ℂ)) ^ z * ratiosConstantFactor z * ((U : ℂ) ^ (1 - z) / (1 - z))‖ ≤
      CD * U + ((2 * Real.pi) ^ (1 / 8 : ℝ) * CC * (8 / 7)) *
        (1 + |a.im + b.im|) ^ As * U ^ (7 / 8 : ℝ) :=
    (norm_add_le _ _).trans (add_le_add h2 h3)
  calc ‖shiftError a b U‖
      ≤ ‖∫ t in (0 : ℝ)..U, shiftIntegrand a b t‖ +
          ‖(U : ℂ) * vonMangoldtSqDirichletSeries z +
            (2 * (Real.pi : ℂ)) ^ z * ratiosConstantFactor z *
              ((U : ℂ) ^ (1 - z) / (1 - z))‖ := norm_sub_le _ _
    _ ≤ C_zeta ^ 2 * 16 ^ 4 * U * (Real.log (2 + U₀ + K)) ^ 4 +
          (CD * U + ((2 * Real.pi) ^ (1 / 8 : ℝ) * CC * (8 / 7)) *
            (1 + |a.im + b.im|) ^ As * U ^ (7 / 8 : ℝ)) := add_le_add h1 hnorm_sum
    _ = _ := by ring

private lemma norm_ibp_error_small_time_le {ϑ ν ε : ℝ} (hϑ_lo : 1 / 2 ≤ ϑ) (hε_lo : 0 < ε)
    (hν_hi : ν ≤ 1 / 4) (hrat : ZetaRatiosHypothesis ϑ ν)
    {g : ℝ → ℝ} {Cg1 : ℝ} (hCg1 : 0 < Cg1) (hbg1 : ∀ t : ℝ, |deriv g t| ≤ Cg1 * |t|)
    {C_zeta CC As : ℝ} (hC_zeta : 0 < C_zeta) (hCC : 0 < CC) (hAs : 0 ≤ As)
    (hlogd : ∀ v : ℝ, ‖logDeriv riemannZeta ((sigma0 : ℂ) + (v : ℂ) * Complex.I)‖ ≤
      C_zeta * (Real.log (2 + |v|)) ^ 2)
    (hC_bd : ∀ z : ℂ, z.re = 2 * eta →
      ‖ratiosConstantFactor z‖ ≤ CC * (1 + |z.im|) ^ As)
    {x : ℝ} (hx : 4 ≤ x) {a b : ℂ} (ha : a.re = eta) (hb : b.re = eta)
    (ha_im : |a.im| ≤ x ^ (ν / 4)) (hb_im : |b.im| ≤ x ^ (ν / 4)) :
    let T : ℝ := 2 * Real.pi * x
    let U₀ : ℝ := x ^ (1 / 2 : ℝ)
    let CD : ℝ := ∑' n : ℕ, Λ n ^ 2 * ((n : ℝ) ^ (-(9 / 8 : ℝ)))
    let C_small : ℝ :=
      Cg1 * (256 * C_zeta ^ 2 * 16 ^ 4 + CD + (2 * Real.pi) ^ (1 / 8 : ℝ) * CC * (8 / 7))
    ‖∫ U in Set.Ioc 0 U₀, ((deriv g (U / T) / T : ℝ) : ℂ) * shiftError a b U‖ ≤
      C_small * (1 + |a.im + b.im|) ^ As * T ^ (ϑ + ε) := by
  intro T U₀ CD C_small
  have _ := (⟨hrat, hν_hi⟩ : _ ∧ _)
  have hx_pos : 0 < x := by linarith
  have hT_pos : 0 < T := by positivity
  have hT_ge1 : 1 ≤ T := by
    have : (3 : ℝ) < Real.pi := Real.pi_gt_three
    dsimp only [T]; nlinarith
  let K : ℝ := x ^ (ν / 4)
  have hK_nn : 0 ≤ K := Real.rpow_nonneg hx_pos.le _
  have hU₀_pos : 0 < U₀ := Real.rpow_pos_of_pos hx_pos _
  have h_dom_ioc : ∀ U ∈ Set.Ioc 0 U₀,
      ‖((deriv g (U / T) / T : ℝ) : ℂ) * shiftError a b U‖ ≤
        (Cg1 / T ^ 2) * (C_zeta ^ 2 * 16 ^ 4 * U₀ ^ 2 * (Real.log (2 + U₀ + K)) ^ 4 +
          CD * U₀ ^ 2 + ((2 * Real.pi) ^ (1 / 8 : ℝ) * CC * (8 / 7)) *
            (1 + |a.im + b.im|) ^ As * U₀ ^ (15 / 8 : ℝ)) := by
    intro U hU
    have hU_pos : 0 < U := hU.1
    have hU_le : U ≤ U₀ := hU.2
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_pos hT_pos]
    have hdg : |deriv g (U / T)| / T ≤ (Cg1 / T ^ 2) * U := by
      have h1 := hbg1 (U / T)
      rw [abs_of_pos (div_pos hU_pos hT_pos)] at h1
      rw [div_le_iff₀ hT_pos]
      calc |deriv g (U / T)| ≤ Cg1 * (U / T) := h1
        _ = (Cg1 / T ^ 2) * U * T := by field_simp [hT_pos.ne']
    have hE_bd := norm_E_small_time_le hlogd hC_bd hC_zeta hCC hU₀_pos hK_nn ha hb ha_im hb_im
      hU_pos hU_le
    have hU_mul : U * ‖shiftError a b U‖ ≤
        C_zeta ^ 2 * 16 ^ 4 * U₀ ^ 2 * (Real.log (2 + U₀ + K)) ^ 4 +
          CD * U₀ ^ 2 + ((2 * Real.pi) ^ (1 / 8 : ℝ) * CC * (8 / 7)) *
            (1 + |a.im + b.im|) ^ As * U₀ ^ (15 / 8 : ℝ) := by
      have h1 := mul_le_mul_of_nonneg_left hE_bd hU_pos.le
      have hU2 : U * U ≤ U₀ ^ 2 := by nlinarith
      have hU15 : U * U ^ (7 / 8 : ℝ) ≤ U₀ ^ (15 / 8 : ℝ) := by
        calc U * U ^ (7 / 8 : ℝ) = U ^ (1 : ℝ) * U ^ (7 / 8 : ℝ) := by rw [Real.rpow_one]
          _ = U ^ ((1 : ℝ) + 7 / 8) := by rw [← Real.rpow_add hU_pos]
          _ ≤ U₀ ^ ((1 : ℝ) + 7 / 8) := Real.rpow_le_rpow hU_pos.le hU_le (by norm_num)
          _ = U₀ ^ (15 / 8 : ℝ) := by norm_num
      have hlog_nn : 0 ≤ Real.log (2 + U₀ + K) := Real.log_nonneg (by linarith)
      have hAs_nn : 0 ≤ (1 + |a.im + b.im|) ^ As :=
        Real.rpow_nonneg (by linarith [abs_nonneg (a.im + b.im)]) _
      have hCD_nn : 0 ≤ CD := tsum_nonneg fun _ ↦ by positivity
      calc U * ‖shiftError a b U‖
          ≤ U * (C_zeta ^ 2 * 16 ^ 4 * U * (Real.log (2 + U₀ + K)) ^ 4 +
              CD * U + ((2 * Real.pi) ^ (1 / 8 : ℝ) * CC * (8 / 7)) *
                (1 + |a.im + b.im|) ^ As * U ^ (7 / 8 : ℝ)) := h1
        _ = C_zeta ^ 2 * 16 ^ 4 * (U * U) * (Real.log (2 + U₀ + K)) ^ 4 +
              CD * (U * U) + ((2 * Real.pi) ^ (1 / 8 : ℝ) * CC * (8 / 7)) *
                (1 + |a.im + b.im|) ^ As * (U * U ^ (7 / 8 : ℝ)) := by ring
        _ ≤ _ := by gcongr
    calc |deriv g (U / T)| / T * ‖shiftError a b U‖
        ≤ ((Cg1 / T ^ 2) * U) * ‖shiftError a b U‖ := mul_le_mul_of_nonneg_right hdg (norm_nonneg _)
      _ = (Cg1 / T ^ 2) * (U * ‖shiftError a b U‖) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hU_mul (by positivity)
  have hint_ioc_le : ‖∫ U in Set.Ioc 0 U₀, ((deriv g (U / T) / T : ℝ) : ℂ) * shiftError a b U‖ ≤
      U₀ * ((Cg1 / T ^ 2) * (C_zeta ^ 2 * 16 ^ 4 * U₀ ^ 2 * (Real.log (2 + U₀ + K)) ^ 4 +
        CD * U₀ ^ 2 + ((2 * Real.pi) ^ (1 / 8 : ℝ) * CC * (8 / 7)) *
          (1 + |a.im + b.im|) ^ As * U₀ ^ (15 / 8 : ℝ))) := by
    have h1 := MeasureTheory.norm_integral_le_of_norm_le_const
      (μ := (volume.restrict (Set.Ioc 0 U₀)))
      (C := (Cg1 / T ^ 2) *
        (C_zeta ^ 2 * 16 ^ 4 * U₀ ^ 2 * (Real.log (2 + U₀ + K)) ^ 4 +
          CD * U₀ ^ 2 + ((2 * Real.pi) ^ (1 / 8 : ℝ) * CC * (8 / 7)) *
            (1 + |a.im + b.im|) ^ As * U₀ ^ (15 / 8 : ℝ)))
      ((ae_restrict_mem measurableSet_Ioc).mono fun U hU ↦ h_dom_ioc U hU)
    rw [MeasureTheory.measureReal_def, MeasureTheory.Measure.restrict_apply_univ, Real.volume_Ioc,
      sub_zero, ENNReal.toReal_ofReal hU₀_pos.le, mul_comm] at h1
    exact h1
  have hU₀_sq : U₀ ^ 2 = x := by
    dsimp only [U₀]; rw [show (x ^ (1 / 2 : ℝ)) ^ 2 = (x ^ (1 / 2 : ℝ)) ^ (2 : ℝ) by norm_cast,
      ← Real.rpow_mul hx_pos.le]; norm_num
  have hU₀_le_x : U₀ ≤ x := by
    dsimp only [U₀]
    simpa using Real.rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ x)
      (by norm_num : (1 / 2 : ℝ) ≤ 1)
  have hK_le_x : K ≤ x :=
    (Real.rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ x)
      (by linarith : ν / 4 ≤ 1)).trans_eq (Real.rpow_one x)
  have hlog_bound : (Real.log (2 + U₀ + K)) ^ 4 ≤ 8192 * U₀ := by
    have h1 := Real.log_le_rpow_div (by positivity : 0 ≤ 2 + U₀ + K)
      (by norm_num : (0 : ℝ) < 1 / 8)
    rw [div_eq_mul_inv, show ((1 / 8 : ℝ))⁻¹ = 8 by norm_num] at h1
    have h2 := pow_le_pow_left₀ (Real.log_nonneg (by linarith)) h1 4
    rw [mul_pow, ← Real.rpow_natCast ((2 + U₀ + K) ^ (1 / 8 : ℝ)) 4,
      ← Real.rpow_mul (by positivity)] at h2
    norm_num at h2
    have hsum_le : 2 + U₀ + K ≤ 3 * x := by linarith
    have hrpow_le : (2 + U₀ + K) ^ (1 / 2 : ℝ) ≤ (3 * x) ^ (1 / 2 : ℝ) :=
      Real.rpow_le_rpow (by positivity) hsum_le (by norm_num)
    have hrpow_split : (3 * x) ^ (1 / 2 : ℝ) ≤ 2 * U₀ := by
      rw [Real.mul_rpow (by norm_num) hx_pos.le]
      have h3_le : (3 : ℝ) ^ (1 / 2 : ℝ) ≤ 2 := by
        rw [← Real.sqrt_eq_rpow]
        exact Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
      exact mul_le_mul_of_nonneg_right h3_le hU₀_pos.le
    calc (Real.log (2 + U₀ + K)) ^ 4
        ≤ (2 + U₀ + K) ^ (1 / 2 : ℝ) * 4096 := h2
      _ ≤ (2 * U₀) * 4096 := mul_le_mul_of_nonneg_right (hrpow_le.trans hrpow_split) (by norm_num)
      _ = 8192 * U₀ := by ring
  have hT2_ge : 36 * x ^ 2 ≤ T ^ 2 := by
    have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
    have h6 : 6 ≤ 2 * Real.pi := by linarith
    have hsq : 36 ≤ (2 * Real.pi) ^ 2 := by nlinarith
    dsimp only [T]; rw [mul_pow]; exact mul_le_mul_of_nonneg_right hsq (sq_nonneg x)
  have h_ratio1 : U₀ * (U₀ ^ 2 * (Real.log (2 + U₀ + K)) ^ 4) / T ^ 2 ≤ 256 := by
    rw [div_le_iff₀ (by positivity)]
    calc U₀ * (U₀ ^ 2 * (Real.log (2 + U₀ + K)) ^ 4)
        ≤ U₀ * (U₀ ^ 2 * (8192 * U₀)) := by gcongr
      _ = 8192 * (U₀ ^ 2 * U₀ ^ 2) := by ring
      _ = 256 * (32 * x ^ 2) := by rw [hU₀_sq]; ring
      _ ≤ 256 * (36 * x ^ 2) := by nlinarith [sq_nonneg x]
      _ ≤ 256 * T ^ 2 := mul_le_mul_of_nonneg_left hT2_ge (by norm_num)
  have h_ratio2 : U₀ * U₀ ^ 2 / T ^ 2 ≤ 1 := by
    rw [div_le_one (by positivity), hU₀_sq]
    calc U₀ * x ≤ x * x := mul_le_mul_of_nonneg_right hU₀_le_x hx_pos.le
      _ = x ^ 2 := (sq x).symm
      _ ≤ 36 * x ^ 2 := by nlinarith [sq_nonneg x]
      _ ≤ T ^ 2 := hT2_ge
  have h_ratio3 : U₀ * U₀ ^ (15 / 8 : ℝ) / T ^ 2 ≤ 1 := by
    rw [div_le_one (by positivity)]
    have h1 : U₀ * U₀ ^ (15 / 8 : ℝ) ≤ x ^ 2 := by
      have hexp : U₀ ^ (1 : ℝ) * U₀ ^ (15 / 8 : ℝ) = U₀ ^ ((1 : ℝ) + 15 / 8) :=
        (Real.rpow_add hU₀_pos 1 (15 / 8)).symm
      have hU0_1 : U₀ ≤ U₀ ^ (1 : ℝ) := (Real.rpow_one U₀).symm.le
      have hx_le : x ^ ((1 : ℝ) + 15 / 8) ≤ x ^ (4 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
      have hx_ge1 : 1 ≤ x := by linarith
      have hx_le2 : U₀ ^ ((1 : ℝ) + 15 / 8) ≤ x ^ 2 := by
        have h15_8 : ((1 : ℝ) + 15 / 8) = 23 / 8 := by norm_num
        have hu_pow : U₀ ^ (23 / 8 : ℝ) = x ^ (23 / 16 : ℝ) := by
          dsimp only [U₀]
          rw [← Real.rpow_mul hx_pos.le]
          congr 1; norm_num
        rw [h15_8, hu_pow]
        calc x ^ (23 / 16 : ℝ) ≤ x ^ (2 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le hx_ge1 (by norm_num)
          _ = x ^ 2 := Real.rpow_natCast x 2
      calc U₀ * U₀ ^ (15 / 8 : ℝ) = U₀ ^ (1 : ℝ) * U₀ ^ (15 / 8 : ℝ) := by rw [Real.rpow_one]
        _ = U₀ ^ ((1 : ℝ) + 15 / 8) := hexp
        _ ≤ x ^ 2 := hx_le2
    exact h1.trans ((by nlinarith [sq_nonneg x] : x ^ 2 ≤ 36 * x ^ 2).trans hT2_ge)
  have hAs_ge1 : 1 ≤ (1 + |a.im + b.im|) ^ As :=
    Real.one_le_rpow (by linarith [abs_nonneg (a.im + b.im)]) hAs
  have hT_ge1' : 1 ≤ T ^ (ϑ + ε) := Real.one_le_rpow hT_ge1 (by linarith [hϑ_lo, hε_lo])
  have hCD_nn : 0 ≤ CD := tsum_nonneg fun _ ↦ by positivity
  calc ‖∫ U in Set.Ioc 0 U₀, ((deriv g (U / T) / T : ℝ) : ℂ) * shiftError a b U‖
      ≤ U₀ * ((Cg1 / T ^ 2) * (C_zeta ^ 2 * 16 ^ 4 * U₀ ^ 2 * (Real.log (2 + U₀ + K)) ^ 4 +
          CD * U₀ ^ 2 + ((2 * Real.pi) ^ (1 / 8 : ℝ) * CC * (8 / 7)) *
            (1 + |a.im + b.im|) ^ As * U₀ ^ (15 / 8 : ℝ))) := hint_ioc_le
    _ = Cg1 * (C_zeta ^ 2 * 16 ^ 4 * (U₀ * (U₀ ^ 2 * (Real.log (2 + U₀ + K)) ^ 4) / T ^ 2) +
          CD * (U₀ * U₀ ^ 2 / T ^ 2) + ((2 * Real.pi) ^ (1 / 8 : ℝ) * CC * (8 / 7)) *
            (1 + |a.im + b.im|) ^ As * (U₀ * U₀ ^ (15 / 8 : ℝ) / T ^ 2)) := by ring
    _ ≤ Cg1 * (C_zeta ^ 2 * 16 ^ 4 * 256 + CD * 1 +
          ((2 * Real.pi) ^ (1 / 8 : ℝ) * CC * (8 / 7)) * (1 + |a.im + b.im|) ^ As * 1) := by
        gcongr
    _ ≤ C_small * (1 + |a.im + b.im|) ^ As * T ^ (ϑ + ε) := by
        dsimp only [C_small]
        have h1 : C_zeta ^ 2 * 16 ^ 4 * 256 + CD * 1 ≤
            (256 * C_zeta ^ 2 * 16 ^ 4 + CD) * (1 + |a.im + b.im|) ^ As := by
          have ha1 := mul_nonneg (by positivity : 0 ≤ 256 * C_zeta ^ 2 * 16 ^ 4 + CD)
            (by linarith : 0 ≤ (1 + |a.im + b.im|) ^ As - 1)
          linarith
        have h2 : Cg1 * (C_zeta ^ 2 * 16 ^ 4 * 256 + CD * 1 +
              ((2 * Real.pi) ^ (1 / 8 : ℝ) * CC * (8 / 7)) * (1 + |a.im + b.im|) ^ As * 1) ≤
            Cg1 * (256 * C_zeta ^ 2 * 16 ^ 4 + CD + (2 * Real.pi) ^ (1 / 8 : ℝ) * CC * (8 / 7)) *
              (1 + |a.im + b.im|) ^ As := by
          have hsum : C_zeta ^ 2 * 16 ^ 4 * 256 + CD * 1 +
                ((2 * Real.pi) ^ (1 / 8 : ℝ) * CC * (8 / 7)) * (1 + |a.im + b.im|) ^ As * 1 ≤
              (256 * C_zeta ^ 2 * 16 ^ 4 + CD + (2 * Real.pi) ^ (1 / 8 : ℝ) * CC * (8 / 7)) *
                (1 + |a.im + b.im|) ^ As := by
            linarith
          exact (mul_le_mul_of_nonneg_left hsum hCg1.le).trans_eq (by ring)
        calc Cg1 * (C_zeta ^ 2 * 16 ^ 4 * 256 + CD * 1 +
                ((2 * Real.pi) ^ (1 / 8 : ℝ) * CC * (8 / 7)) * (1 + |a.im + b.im|) ^ As * 1)
            ≤ (Cg1 * (256 * C_zeta ^ 2 * 16 ^ 4 + CD +
                (2 * Real.pi) ^ (1 / 8 : ℝ) * CC * (8 / 7)) * (1 + |a.im + b.im|) ^ As) * 1 := by
              linarith
          _ ≤ (Cg1 * (256 * C_zeta ^ 2 * 16 ^ 4 + CD +
                (2 * Real.pi) ^ (1 / 8 : ℝ) * CC * (8 / 7)) * (1 + |a.im + b.im|) ^ As) *
                T ^ (ϑ + ε) :=
              mul_le_mul_of_nonneg_left hT_ge1' (by positivity)
          _ = _ := by ring

/-- Combined large-time (`(4.13)`) and small-time (`(4.14)`) uniform bound `(4.15)` on the
integrated-by-parts ratios remainder. -/
theorem norm_ibp_error_le {ϑ ν : ℝ} (hϑ_lo : 1 / 2 ≤ ϑ) (hϑ_hi : ϑ < thetaStar)
    (hν_lo : 0 < ν) (hν_hi : ν ≤ 1 / 4) (hrat : ZetaRatiosHypothesis ϑ ν)
    {h : ℕ} {g : ℝ → ℝ} (hg : g = timeWeightPlus h ∨ g = timeWeightMinus h)
    {ε : ℝ} (hε_lo : 0 < ε) (hε_hi : ε < 7 / 8 - ϑ) :
    ∃ C As x₀ : ℝ, 0 < C ∧ 0 ≤ As ∧ 2 ≤ x₀ ∧ ∀ x : ℝ, x₀ ≤ x →
      let T : ℝ := 2 * Real.pi * x
      let K : ℝ := x ^ (ν / 4)
      ∀ a b : ℂ, a.re = eta → b.re = eta → |a.im| ≤ K → |b.im| ≤ K →
        let z := a + b
        let f : ℝ → ℂ := fun t ↦
          logDeriv riemannZeta ((1 / 2 : ℂ) + a + (t : ℂ) * Complex.I) *
          logDeriv riemannZeta ((1 / 2 : ℂ) + b - (t : ℂ) * Complex.I)
        let E : ℝ → ℂ := fun U ↦
          (∫ t in (0 : ℝ)..U, f t) - ((U : ℂ) * vonMangoldtSqDirichletSeries z +
            (2 * (Real.pi : ℂ)) ^ z * ratiosConstantFactor z * ((U : ℂ) ^ (1 - z) / (1 - z)))
        ‖∫ U in Set.Ioi (0 : ℝ), ((deriv g (U / T) / T : ℝ) : ℂ) * E U‖ ≤
          C * (1 + |a.im + b.im|) ^ As * T ^ (ϑ + ε) := by
  have _ := (⟨hϑ_hi, hε_hi⟩ : _ ∧ _)
  have hadm := isAdmissible_either hg
  obtain ⟨_, _, _, _, _, ⟨Cg1, hCg1, hbg1⟩, _, _⟩ := hadm
  obtain ⟨C_ld, U₀_ld, hC_ld, _, hmean⟩ := exists_norm_logDeriv_mean_sub_le hν_lo hrat hε_lo
  obtain ⟨C_zeta, hC_zeta, hlogd⟩ := exists_norm_logDeriv_riemannZeta_sigma0_le hrat
  obtain ⟨CC, As, hCC, hAs, hC_bd⟩ := norm_ratiosConstantFactor_le
  have h_dg_rpow : IntegrableOn (fun v : ℝ ↦ |deriv g v| * v ^ (ϑ + ε)) (Set.Ioi 0) :=
    integrableOn_abs_deriv_timeWeight_mul_rpow hg (by linarith [hϑ_lo, hε_lo])
  let I_dg : ℝ := ∫ v in Set.Ioi (0 : ℝ), |deriv g v| * v ^ (ϑ + ε)
  have hI_dg_nn : 0 ≤ I_dg :=
    MeasureTheory.setIntegral_nonneg measurableSet_Ioi fun v hv ↦
      mul_nonneg (abs_nonneg _) (Real.rpow_nonneg (Set.mem_Ioi.mp hv).le _)
  let CD : ℝ := ∑' n : ℕ, Λ n ^ 2 * ((n : ℝ) ^ (-(9 / 8 : ℝ)))
  let C_small : ℝ :=
    Cg1 * (256 * C_zeta ^ 2 * 16 ^ 4 + CD + (2 * Real.pi) ^ (1 / 8 : ℝ) * CC * (8 / 7))
  let C_tot : ℝ := C_ld * I_dg + C_small + 1
  refine ⟨C_tot, As, max (U₀_ld ^ 2) 4, by positivity, hAs,
    by linarith [le_max_right (U₀_ld ^ 2) 4], fun x hx ↦ ?_⟩
  have hx4 : 4 ≤ x := (le_max_right _ _).trans hx
  have hx_pos : 0 < x := by linarith
  let T : ℝ := 2 * Real.pi * x
  have hT_pos : 0 < T := by positivity
  let K : ℝ := x ^ (ν / 4)
  let U₀ : ℝ := x ^ (1 / 2 : ℝ)
  have hU₀_pos : 0 < U₀ := Real.rpow_pos_of_pos hx_pos _
  have hU₀_ge_ld : U₀_ld ≤ U₀ := by
    have h1 := Real.rpow_le_rpow (by positivity) ((le_max_left (U₀_ld ^ 2) 4).trans hx)
      (by norm_num : (0 : ℝ) ≤ 1 / 2)
    rw [show U₀_ld ^ 2 = U₀_ld ^ (2 : ℝ) by norm_cast, ← Real.rpow_mul (by positivity)] at h1
    norm_num at h1; exact h1
  have hK_eq_U₀ : K = U₀ ^ (ν / 2) := by
    dsimp only [K, U₀]
    rw [← Real.rpow_mul hx_pos.le]; congr 1; ring
  dsimp only
  intro a b ha hb ha_im hb_im
  change ‖∫ U in Set.Ioi (0 : ℝ), ((deriv g (U / T) / T : ℝ) : ℂ) * shiftError a b U‖ ≤
    C_tot * (1 + |a.im + b.im|) ^ As * T ^ (ϑ + ε)
  obtain ⟨_, _, hint_dgE, _⟩ := ibp_shift_time_integral hrat hg hT_pos ha hb
  have hint_dgE' :
      IntegrableOn (fun U : ℝ ↦ ((deriv g (U / T) / T : ℝ) : ℂ) * shiftError a b U)
        (Set.Ioi 0) := hint_dgE
  have hunion : Set.Ioc 0 U₀ ∪ Set.Ioi U₀ = Set.Ioi 0 := Set.Ioc_union_Ioi_eq_Ioi hU₀_pos.le
  rw [← hunion, MeasureTheory.setIntegral_union (Set.Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
    (hint_dgE'.mono_set Set.Ioc_subset_Ioi_self)
    (hint_dgE'.mono_set (Set.Ioi_subset_Ioi hU₀_pos.le))]
  have h_large : ‖∫ U in Set.Ioi U₀, ((deriv g (U / T) / T : ℝ) : ℂ) * shiftError a b U‖ ≤
      C_ld * I_dg * T ^ (ϑ + ε) := by
    have hdom : ∀ U ∈ Set.Ioi U₀,
        ‖((deriv g (U / T) / T : ℝ) : ℂ) * shiftError a b U‖ ≤
          C_ld * (|deriv g (U / T)| * (U / T) ^ (ϑ + ε) / T) * T ^ (ϑ + ε) := by
      intro U hU
      have hU_gt : U₀ < U := Set.mem_Ioi.mp hU
      have hU_pos : 0 < U := hU₀_pos.trans hU_gt
      have hU_ld : U₀_ld ≤ U := hU₀_ge_ld.trans hU_gt.le
      have ha_U : |a.im| ≤ U ^ (ν / 2) := ha_im.trans (by
        change K ≤ U ^ (ν / 2)
        rw [hK_eq_U₀]; exact Real.rpow_le_rpow hU₀_pos.le hU_gt.le (by positivity))
      have hb_U : |b.im| ≤ U ^ (ν / 2) := hb_im.trans (by
        change K ≤ U ^ (ν / 2)
        rw [hK_eq_U₀]; exact Real.rpow_le_rpow hU₀_pos.le hU_gt.le (by positivity))
      have hE_bd : ‖shiftError a b U‖ ≤ C_ld * U ^ (ϑ + ε) :=
        hmean U hU_ld a b ha hb ha_U hb_U
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_pos hT_pos]
      have hU_split : U ^ (ϑ + ε) = (U / T) ^ (ϑ + ε) * T ^ (ϑ + ε) := by
        rw [Real.div_rpow hU_pos.le hT_pos.le,
          div_mul_cancel₀ _ (Real.rpow_pos_of_pos hT_pos _).ne']
      calc |deriv g (U / T)| / T * ‖shiftError a b U‖
          ≤ |deriv g (U / T)| / T * (C_ld * U ^ (ϑ + ε)) := by gcongr
        _ = C_ld * (|deriv g (U / T)| * (U / T) ^ (ϑ + ε) / T) * T ^ (ϑ + ε) := by
            rw [hU_split]; ring
    have hint_major : IntegrableOn
        (fun U : ℝ ↦ C_ld * (|deriv g (U / T)| * (U / T) ^ (ϑ + ε) / T) * T ^ (ϑ + ε))
        (Set.Ioi 0) := by
      have h_scale :
          IntegrableOn (fun U : ℝ ↦ |deriv g (U / T)| * (U / T) ^ (ϑ + ε)) (Set.Ioi 0) := by
        have hcomp := (MeasureTheory.integrableOn_Ioi_comp_mul_left_iff
          (fun U : ℝ ↦ |deriv g (U / T)| * (U / T) ^ (ϑ + ε)) 0 hT_pos).mp
        rw [mul_zero] at hcomp
        refine hcomp ?_
        simpa [mul_div_cancel_left₀ _ hT_pos.ne'] using h_dg_rpow
      exact ((h_scale.div_const T).const_mul C_ld).mul_const _
    calc ‖∫ U in Set.Ioi U₀, ((deriv g (U / T) / T : ℝ) : ℂ) * shiftError a b U‖
        ≤ ∫ U in Set.Ioi U₀, ‖((deriv g (U / T) / T : ℝ) : ℂ) * shiftError a b U‖ :=
          MeasureTheory.norm_integral_le_integral_norm _
      _ ≤ ∫ U in Set.Ioi U₀,
            C_ld * (|deriv g (U / T)| * (U / T) ^ (ϑ + ε) / T) * T ^ (ϑ + ε) :=
          MeasureTheory.setIntegral_mono_on
            (hint_dgE'.mono_set (Set.Ioi_subset_Ioi hU₀_pos.le)).norm
            (hint_major.mono_set (Set.Ioi_subset_Ioi hU₀_pos.le)) measurableSet_Ioi hdom
      _ ≤ ∫ U in Set.Ioi (0 : ℝ),
            C_ld * (|deriv g (U / T)| * (U / T) ^ (ϑ + ε) / T) * T ^ (ϑ + ε) := by
          refine MeasureTheory.setIntegral_mono_set hint_major ?_
            (Set.Ioi_subset_Ioi hU₀_pos.le).eventuallySubset
          filter_upwards [ae_restrict_mem measurableSet_Ioi] with U hU
          have hu_nn : 0 ≤ (U / T) ^ (ϑ + ε) :=
            Real.rpow_nonneg (div_nonneg (Set.mem_Ioi.mp hU).le hT_pos.le) _
          exact mul_nonneg (mul_nonneg hC_ld.le
            (div_nonneg (mul_nonneg (abs_nonneg _) hu_nn) hT_pos.le))
            (Real.rpow_nonneg hT_pos.le _)
      _ = C_ld * I_dg * T ^ (ϑ + ε) := by
          rw [MeasureTheory.integral_mul_const, MeasureTheory.integral_const_mul,
            integral_Ioi_comp_mul_left _ hT_pos, smul_eq_mul]
          have hrew : (∫ v in Set.Ioi (0 : ℝ),
              |deriv g ((T * v) / T)| * ((T * v) / T) ^ (ϑ + ε) / T) = I_dg / T := by
            rw [MeasureTheory.integral_div]
            congr 1
            refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun v _ ↦ ?_
            rw [mul_div_cancel_left₀ v hT_pos.ne']
          rw [hrew, mul_div_cancel₀ _ hT_pos.ne']
  have h_small : ‖∫ U in Set.Ioc 0 U₀, ((deriv g (U / T) / T : ℝ) : ℂ) * shiftError a b U‖ ≤
      C_small * (1 + |a.im + b.im|) ^ As * T ^ (ϑ + ε) :=
    norm_ibp_error_small_time_le hϑ_lo hε_lo hν_hi hrat hCg1 hbg1 hC_zeta hCC hAs hlogd hC_bd
      hx4 ha hb ha_im hb_im
  have hAs_ge1 : 1 ≤ (1 + |a.im + b.im|) ^ As :=
    Real.one_le_rpow (by linarith [abs_nonneg (a.im + b.im)]) hAs
  have hT_nn : 0 ≤ T ^ (ϑ + ε) := Real.rpow_nonneg hT_pos.le _
  have hAs_nn : 0 ≤ (1 + |a.im + b.im|) ^ As :=
    Real.rpow_nonneg (by linarith [abs_nonneg (a.im + b.im)]) _
  calc ‖(∫ U in Set.Ioc 0 U₀, ((deriv g (U / T) / T : ℝ) : ℂ) * shiftError a b U) +
        ∫ U in Set.Ioi U₀, ((deriv g (U / T) / T : ℝ) : ℂ) * shiftError a b U‖
      ≤ ‖∫ U in Set.Ioc 0 U₀, ((deriv g (U / T) / T : ℝ) : ℂ) * shiftError a b U‖ +
          ‖∫ U in Set.Ioi U₀, ((deriv g (U / T) / T : ℝ) : ℂ) * shiftError a b U‖ := norm_add_le _ _
    _ ≤ C_small * (1 + |a.im + b.im|) ^ As * T ^ (ϑ + ε) + C_ld * I_dg * T ^ (ϑ + ε) :=
          add_le_add h_small h_large
    _ ≤ (C_ld * I_dg + C_small) * (1 + |a.im + b.im|) ^ As * T ^ (ϑ + ε) := by
          have h1 : C_ld * I_dg ≤ C_ld * I_dg * (1 + |a.im + b.im|) ^ As :=
            le_mul_of_one_le_right (mul_nonneg hC_ld.le hI_dg_nn) hAs_ge1
          have h2 : C_ld * I_dg * T ^ (ϑ + ε) ≤
              C_ld * I_dg * (1 + |a.im + b.im|) ^ As * T ^ (ϑ + ε) :=
            mul_le_mul_of_nonneg_right h1 hT_nn
          linarith [show (C_ld * I_dg + C_small) * (1 + |a.im + b.im|) ^ As * T ^ (ϑ + ε) =
            C_small * (1 + |a.im + b.im|) ^ As * T ^ (ϑ + ε) +
              C_ld * I_dg * (1 + |a.im + b.im|) ^ As * T ^ (ϑ + ε) by ring]
    _ ≤ C_tot * (1 + |a.im + b.im|) ^ As * T ^ (ϑ + ε) := by
          dsimp only [C_tot]
          have : 0 ≤ (1 + |a.im + b.im|) ^ As * T ^ (ϑ + ε) := mul_nonneg hAs_nn hT_nn
          nlinarith

end Papers.arxiv_2610_32672
