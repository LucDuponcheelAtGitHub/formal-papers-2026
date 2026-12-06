module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: João Fontinha, Jorge Buescu, Jaouen
   Ramalho, "Laplace measure transitions and ghosts for meromorphic functions",
   arXiv:2604.04162, https://arxiv.org/abs/2604.04162. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.NumberTheory.Harmonic.EulerMascheroni

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.NumberTheory.Harmonic.GammaDeriv

/-!
# Euler–Mascheroni Double-Exponential Integral Identity

This module establishes the real-analytic Euler–Mascheroni integral identity used in the proof of
Theorem `thm:ghost` (Section 6, L1098–1100) of Fontinha–Buescu–Ramalho (`arXiv:2604.04162`):
$$
\int_{-\infty}^0 (1 - e^{-e^u})\,du - \int_0^{+\infty} e^{-e^u}\,du
  = -\int_0^{+\infty} (\log t) e^{-t}\,dt = \gamma,
$$
where $\gamma$ is `Real.eulerMascheroniConstant`.

All theorems are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source correspondence

- `Revised_Laplace_ghosts.tex`:
  - Theorem 6.4 (L1096–1099): `integrableOn_exp_neg_exp_Ioi`,
    `integrableOn_one_sub_exp_neg_exp_Iic`, `integral_one_sub_exp_neg_exp_Iic_sub_Ioi`.
-/

public section

namespace Papers.arxiv_2604_04162

open Filter MeasureTheory Set
open scoped Topology

/-- Integrability of `u ↦ Real.exp (-Real.exp u)` on `(0, ∞)`. -/
theorem integrableOn_exp_neg_exp_Ioi :
    IntegrableOn (fun u : ℝ ↦ Real.exp (-Real.exp u)) (Ioi 0) := by
  refine (integrableOn_exp_mul_Ioi (by norm_num : (-1 : ℝ) < 0) 0).mono'
    ((by fun_prop : Continuous fun u : ℝ ↦ Real.exp (-Real.exp u)).aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u _
  rw [Real.norm_of_nonneg (Real.exp_pos _).le, neg_one_mul, Real.exp_le_exp]
  linarith [Real.add_one_le_exp u]

/-- Integrability of `u ↦ 1 - Real.exp (-Real.exp u)` on `(-∞, 0]`. -/
theorem integrableOn_one_sub_exp_neg_exp_Iic :
    IntegrableOn (fun u : ℝ ↦ 1 - Real.exp (-Real.exp u)) (Iic 0) := by
  refine (integrableOn_exp_mul_Iic (by norm_num : (0 : ℝ) < 1) 0).mono'
    ((by fun_prop : Continuous fun u : ℝ ↦ 1 - Real.exp (-Real.exp u)).aestronglyMeasurable) ?_
  filter_upwards with u
  have h0 : 0 ≤ 1 - Real.exp (-Real.exp u) :=
    sub_nonneg.2 (Real.exp_le_one_iff.2 (neg_nonpos.2 (Real.exp_pos _).le))
  rw [Real.norm_of_nonneg h0, one_mul]
  linarith [Real.add_one_le_exp (-Real.exp u)]

private lemma integrableOn_log_mul_exp_neg_Ioi :
    IntegrableOn (fun t : ℝ ↦ Real.log t * Real.exp (-t)) (Ioi 0) := by
  have hIoc : IntegrableOn (fun t : ℝ ↦ Real.log t * Real.exp (-t)) (Ioc 0 1) := by
    have hrpow : IntegrableOn (fun t : ℝ ↦ 2 * t ^ ((-1 / 2 : ℝ))) (Ioc 0 1) :=
      (intervalIntegral.intervalIntegrable_rpow' (a := (0 : ℝ)) (b := 1)
        (r := -1 / 2) (by norm_num)).1.const_mul 2
    refine hrpow.mono' ((by fun_prop : Measurable fun t : ℝ ↦
        Real.log t * Real.exp (-t)).aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ⟨ht0, ht1⟩
    have hlog_neg : Real.log t ≤ 0 := Real.log_nonpos ht0.le ht1
    have hbd_log : -Real.log t ≤ 2 * t ^ ((-1 / 2 : ℝ)) := by
      have h1 := Real.neg_rpow_div_le_log ht0.le (by norm_num : (0 : ℝ) < 1 / 2)
      rw [show -(1 / 2 : ℝ) = -1 / 2 by norm_num] at h1
      linarith
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonpos hlog_neg, abs_of_pos (Real.exp_pos _)]
    have hexp1 : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.2 (neg_nonpos.2 ht0.le)
    calc
      -Real.log t * Real.exp (-t) ≤ -Real.log t * 1 :=
          mul_le_mul_of_nonneg_left hexp1 (neg_nonneg.2 hlog_neg)
      _ = -Real.log t := mul_one _
      _ ≤ 2 * t ^ ((-1 / 2 : ℝ)) := hbd_log
  have hIoi1 : IntegrableOn (fun t : ℝ ↦ Real.log t * Real.exp (-t)) (Ioi 1) := by
    have hdom : IntegrableOn (fun t : ℝ ↦ 2 * Real.exp (-(1 / 2 : ℝ) * t)) (Ioi 1) :=
      (integrableOn_exp_mul_Ioi (by norm_num : -(1 / 2 : ℝ) < 0) 1).const_mul 2
    refine hdom.mono' ((by fun_prop : Measurable fun t : ℝ ↦
        Real.log t * Real.exp (-t)).aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 1 < t)
    have hlog_pos : 0 ≤ Real.log t := Real.log_nonneg ht.le
    have ht_exp : t ≤ 2 * Real.exp (t / 2) := by linarith [Real.add_one_le_exp (t / 2)]
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hlog_pos, abs_of_pos (Real.exp_pos _)]
    calc
      Real.log t * Real.exp (-t) ≤ t * Real.exp (-t) :=
          mul_le_mul_of_nonneg_right (Real.log_le_self (by linarith)) (Real.exp_pos _).le
      _ ≤ (2 * Real.exp (t / 2)) * Real.exp (-t) :=
          mul_le_mul_of_nonneg_right ht_exp (Real.exp_pos _).le
      _ = 2 * Real.exp (-(1 / 2 : ℝ) * t) := by
          rw [mul_assoc, ← Real.exp_add]; congr 2; ring
  rw [← Set.Ioc_union_Ioi_eq_Ioi (a := (0 : ℝ)) (b := 1) zero_le_one]
  exact hIoc.union hIoi1

private lemma intervalIntegrable_log_mul_exp_neg {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    IntervalIntegrable (fun t : ℝ ↦ Real.log t * Real.exp (-t)) volume a b := by
  have hc : ContinuousOn (fun t : ℝ ↦ Real.log t * Real.exp (-t)) (uIcc a b) := fun t ht ↦ by
    rw [uIcc_of_le hab] at ht
    have ht0 : t ≠ 0 := (ha.trans_le ht.1).ne'
    exact ((Real.continuousAt_log ht0).mul
      (Real.continuous_exp.continuousAt.comp continuousAt_neg)).continuousWithinAt
  exact hc.intervalIntegrable

/-- The Euler–Mascheroni double-exponential integral identity:
`(∫ u in Iic 0, (1 - exp (-exp u))) - (∫ u in Ioi 0, exp (-exp u)) = γ`. -/
theorem integral_one_sub_exp_neg_exp_Iic_sub_Ioi :
    (∫ u in Iic (0 : ℝ), (1 - Real.exp (-Real.exp u))) -
      (∫ u in Ioi (0 : ℝ), Real.exp (-Real.exp u)) = Real.eulerMascheroniConstant := by
  have hleft_eq : (∫ u in Iic (0 : ℝ), (1 - Real.exp (-Real.exp u))) =
      -∫ t in Ioc (0 : ℝ) 1, Real.log t * Real.exp (-t) := by
    have hseq : ∀ n : ℕ, 1 ≤ n →
        (∫ u in (-(n : ℝ))..0, (1 - Real.exp (-Real.exp u))) +
          (∫ t in (Real.exp (-(n : ℝ)))..1, Real.log t * Real.exp (-t)) =
          (n : ℝ) * (1 - Real.exp (-Real.exp (-(n : ℝ)))) := fun n _ ↦ by
      have hle : Real.exp (-(n : ℝ)) ≤ 1 :=
        Real.exp_le_one_iff.2 (neg_nonpos.2 (Nat.cast_nonneg n))
      have hsub : ∫ u in (-(n : ℝ))..0, (1 - Real.exp (-Real.exp u)) =
          ∫ t in (Real.exp (-(n : ℝ)))..1, (1 - Real.exp (-t)) / t := by
        have hcomp := intervalIntegral.integral_comp_mul_deriv'
          (a := -(n : ℝ)) (b := 0) (f := Real.exp) (f' := Real.exp)
          (g := fun t : ℝ ↦ (1 - Real.exp (-t)) / t)
          (fun u _ ↦ Real.hasDerivAt_exp u) Real.continuous_exp.continuousOn
          (fun t ht ↦ by
            obtain ⟨u, _, hu⟩ := ht
            have ht0 : 0 < t := hu ▸ Real.exp_pos u
            exact ((continuousAt_const.sub
              (Real.continuous_exp.continuousAt.comp continuousAt_neg)).div
              continuousAt_id ht0.ne').continuousWithinAt)
        rw [Real.exp_zero] at hcomp
        rw [← hcomp]
        refine intervalIntegral.integral_congr fun u _ ↦ ?_
        dsimp [Function.comp_def]
        rw [div_mul_cancel₀ _ (Real.exp_pos u).ne']
      have hftc : (∫ t in (Real.exp (-(n : ℝ)))..1,
            ((1 - Real.exp (-t)) / t + Real.log t * Real.exp (-t))) =
          Real.log 1 * (1 - Real.exp (-1)) -
            Real.log (Real.exp (-(n : ℝ))) * (1 - Real.exp (-Real.exp (-(n : ℝ)))) := by
        have hd : ∀ t ∈ uIcc (Real.exp (-(n : ℝ))) 1,
            HasDerivAt (fun x : ℝ ↦ Real.log x * (1 - Real.exp (-x)))
              ((1 - Real.exp (-t)) / t + Real.log t * Real.exp (-t)) t := fun t ht ↦ by
          rw [uIcc_of_le hle] at ht
          have ht0 : t ≠ 0 := ((Real.exp_pos _).trans_le ht.1).ne'
          have h1 := Real.hasDerivAt_log ht0
          have h2 : HasDerivAt (fun x : ℝ ↦ 1 - Real.exp (-x)) (Real.exp (-t)) t :=
            ((hasDerivAt_const t (1 : ℝ)).fun_sub ((hasDerivAt_id t).neg.exp)).congr_deriv
              (by simp)
          exact (h1.fun_mul h2).congr_deriv (by ring)
        have hc : ContinuousOn (fun t : ℝ ↦ (1 - Real.exp (-t)) / t + Real.log t * Real.exp (-t))
            (uIcc (Real.exp (-(n : ℝ))) 1) := fun t ht ↦ by
          rw [uIcc_of_le hle] at ht
          have ht0 : t ≠ 0 := ((Real.exp_pos _).trans_le ht.1).ne'
          have hc1 : ContinuousAt (fun x : ℝ ↦ (1 - Real.exp (-x)) / x) t :=
            (continuousAt_const.sub
              (Real.continuous_exp.continuousAt.comp continuousAt_neg)).div continuousAt_id ht0
          have hc2 : ContinuousAt (fun x : ℝ ↦ Real.log x * Real.exp (-x)) t :=
            (Real.continuousAt_log ht0).mul (Real.continuous_exp.continuousAt.comp continuousAt_neg)
          exact (hc1.add hc2).continuousWithinAt
        exact intervalIntegral.integral_eq_sub_of_hasDerivAt hd hc.intervalIntegrable
      have hi1 : IntervalIntegrable (fun t : ℝ ↦ (1 - Real.exp (-t)) / t) volume
          (Real.exp (-(n : ℝ))) 1 := by
        have hc : ContinuousOn (fun t : ℝ ↦ (1 - Real.exp (-t)) / t)
            (uIcc (Real.exp (-(n : ℝ))) 1) := fun t ht ↦ by
          rw [uIcc_of_le hle] at ht
          have ht0 : t ≠ 0 := ((Real.exp_pos _).trans_le ht.1).ne'
          exact ((continuousAt_const.sub
            (Real.continuous_exp.continuousAt.comp continuousAt_neg)).div
            continuousAt_id ht0).continuousWithinAt
        exact hc.intervalIntegrable
      have hi2 := intervalIntegrable_log_mul_exp_neg (Real.exp_pos _) hle
      rw [hsub, ← intervalIntegral.integral_add hi1 hi2, hftc, Real.log_one, zero_mul, zero_sub,
        Real.log_exp]
      ring
    have hlim1 : Tendsto (fun n : ℕ ↦ ∫ u in (-(n : ℝ))..0, (1 - Real.exp (-Real.exp u)))
        atTop (𝓝 (∫ u in Iic (0 : ℝ), (1 - Real.exp (-Real.exp u)))) :=
      intervalIntegral_tendsto_integral_Iic 0 integrableOn_one_sub_exp_neg_exp_Iic
        (Filter.tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop)
    have hlim2 : Tendsto (fun n : ℕ ↦ ∫ t in (Real.exp (-(n : ℝ)))..1, Real.log t * Real.exp (-t))
        atTop (𝓝 (∫ t in Ioc (0 : ℝ) 1, Real.log t * Real.exp (-t))) := by
      have hcongr : (fun n : ℕ ↦ ∫ t in (Real.exp (-(n : ℝ)))..1, Real.log t * Real.exp (-t)) =
          fun n : ℕ ↦ ∫ t in Ioc (Real.exp (-(n : ℝ))) 1, Real.log t * Real.exp (-t) := by
        ext n
        exact intervalIntegral.integral_of_le
          (Real.exp_le_one_iff.2 (neg_nonpos.2 (Nat.cast_nonneg n)))
      rw [hcongr]
      have hmono : Monotone (fun n : ℕ ↦ Ioc (Real.exp (-(n : ℝ))) 1) := fun m n hmn ↦
        Ioc_subset_Ioc_left (Real.exp_le_exp.2 (by gcongr))
      have hunion : (⋃ n : ℕ, Ioc (Real.exp (-(n : ℝ))) 1) = Ioc (0 : ℝ) 1 := by
        ext t
        simp only [mem_iUnion, mem_Ioc]
        constructor
        · rintro ⟨n, hn1, hn2⟩; exact ⟨(Real.exp_pos _).trans hn1, hn2⟩
        · rintro ⟨ht0, ht1⟩
          obtain ⟨n, hn⟩ := (Real.tendsto_exp_neg_atTop_nhds_zero.comp
            tendsto_natCast_atTop_atTop).eventually (eventually_lt_nhds ht0) |>.exists
          exact ⟨n, hn, ht1⟩
      have hlim := tendsto_setIntegral_of_monotone (fun _ ↦ measurableSet_Ioc) hmono
        (hunion ▸ integrableOn_log_mul_exp_neg_Ioi.mono_set Ioc_subset_Ioi_self)
      rwa [hunion] at hlim
    have hlim3 : Tendsto (fun n : ℕ ↦ (n : ℝ) * (1 - Real.exp (-Real.exp (-(n : ℝ)))))
        atTop (𝓝 0) := by
      have h0 : Tendsto (fun x : ℝ ↦ x ^ (1 : ℝ) * Real.exp (-1 * x)) atTop (𝓝 0) :=
        tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 1 zero_lt_one
      have h0n : Tendsto (fun n : ℕ ↦ (n : ℝ) * Real.exp (-(n : ℝ))) atTop (𝓝 0) :=
        (h0.comp tendsto_natCast_atTop_atTop).congr fun n ↦ by simp
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h0n
        (Filter.Eventually.of_forall fun n ↦ ?_) (Filter.Eventually.of_forall fun n ↦ ?_)
      · have : 0 ≤ 1 - Real.exp (-Real.exp (-(n : ℝ))) :=
          sub_nonneg.2 (Real.exp_le_one_iff.2 (neg_nonpos.2 (Real.exp_pos _).le))
        positivity
      · have hle : 1 - Real.exp (-Real.exp (-(n : ℝ))) ≤ Real.exp (-(n : ℝ)) := by
          linarith [Real.add_one_le_exp (-Real.exp (-(n : ℝ)))]
        exact mul_le_mul_of_nonneg_left hle (Nat.cast_nonneg n)
    have hadd' : Tendsto (fun n : ℕ ↦ (n : ℝ) * (1 - Real.exp (-Real.exp (-(n : ℝ)))))
        atTop (𝓝 ((∫ u in Iic (0 : ℝ), (1 - Real.exp (-Real.exp u))) +
          ∫ t in Ioc (0 : ℝ) 1, Real.log t * Real.exp (-t))) :=
      (hlim1.add hlim2).congr' (by
        filter_upwards [eventually_ge_atTop 1] with n hn; exact hseq n hn)
    linarith [tendsto_nhds_unique hadd' hlim3]
  have hright_eq : (∫ u in Ioi (0 : ℝ), Real.exp (-Real.exp u)) =
      ∫ t in Ioi (1 : ℝ), Real.log t * Real.exp (-t) := by
    have hseq : ∀ n : ℕ, 1 ≤ n →
        -(∫ u in (0 : ℝ)..(n : ℝ), Real.exp (-Real.exp u)) +
          (∫ t in (1 : ℝ)..(Real.exp (n : ℝ)), Real.log t * Real.exp (-t)) =
          -(n : ℝ) * Real.exp (-Real.exp (n : ℝ)) := fun n _ ↦ by
      have hle : 1 ≤ Real.exp (n : ℝ) := Real.one_le_exp (Nat.cast_nonneg n)
      have hsub : ∫ u in (0 : ℝ)..(n : ℝ), Real.exp (-Real.exp u) =
          ∫ t in (1 : ℝ)..(Real.exp (n : ℝ)), Real.exp (-t) / t := by
        have hcomp := intervalIntegral.integral_comp_mul_deriv'
          (a := 0) (b := (n : ℝ)) (f := Real.exp) (f' := Real.exp)
          (g := fun t : ℝ ↦ Real.exp (-t) / t)
          (fun u _ ↦ Real.hasDerivAt_exp u) Real.continuous_exp.continuousOn
          (fun t ht ↦ by
            obtain ⟨u, _, hu⟩ := ht
            have ht0 : 0 < t := hu ▸ Real.exp_pos u
            exact ((Real.continuous_exp.continuousAt.comp continuousAt_neg).div
              continuousAt_id ht0.ne').continuousWithinAt)
        rw [Real.exp_zero] at hcomp
        rw [← hcomp]
        refine intervalIntegral.integral_congr fun u _ ↦ ?_
        dsimp [Function.comp_def]
        rw [div_mul_cancel₀ _ (Real.exp_pos u).ne']
      have hftc : (∫ t in (1 : ℝ)..(Real.exp (n : ℝ)),
            (-Real.exp (-t) / t + Real.log t * Real.exp (-t))) =
          -Real.log (Real.exp (n : ℝ)) * Real.exp (-Real.exp (n : ℝ)) -
            (-Real.log 1 * Real.exp (-1)) := by
        have hd : ∀ t ∈ uIcc (1 : ℝ) (Real.exp (n : ℝ)),
            HasDerivAt (fun x : ℝ ↦ -Real.log x * Real.exp (-x))
              (-Real.exp (-t) / t + Real.log t * Real.exp (-t)) t := fun t ht ↦ by
          rw [uIcc_of_le hle] at ht
          have ht0 : t ≠ 0 := (zero_lt_one.trans_le ht.1).ne'
          have h1 := (Real.hasDerivAt_log ht0).fun_neg
          have h2 : HasDerivAt (fun x : ℝ ↦ Real.exp (-x)) (-Real.exp (-t)) t :=
            ((hasDerivAt_id t).neg.exp).congr_deriv (by simp)
          exact (h1.fun_mul h2).congr_deriv (by ring)
        have hc : ContinuousOn (fun t : ℝ ↦ -Real.exp (-t) / t + Real.log t * Real.exp (-t))
            (uIcc (1 : ℝ) (Real.exp (n : ℝ))) := fun t ht ↦ by
          rw [uIcc_of_le hle] at ht
          have ht0 : t ≠ 0 := (zero_lt_one.trans_le ht.1).ne'
          have hc1 : ContinuousAt (fun x : ℝ ↦ -Real.exp (-x) / x) t :=
            (Real.continuous_exp.continuousAt.comp continuousAt_neg).neg.div continuousAt_id ht0
          have hc2 : ContinuousAt (fun x : ℝ ↦ Real.log x * Real.exp (-x)) t :=
            (Real.continuousAt_log ht0).mul (Real.continuous_exp.continuousAt.comp continuousAt_neg)
          exact (hc1.add hc2).continuousWithinAt
        exact intervalIntegral.integral_eq_sub_of_hasDerivAt hd hc.intervalIntegrable
      have hi1 : IntervalIntegrable (fun t : ℝ ↦ -Real.exp (-t) / t) volume
          1 (Real.exp (n : ℝ)) := by
        have hc : ContinuousOn (fun t : ℝ ↦ -Real.exp (-t) / t)
            (uIcc (1 : ℝ) (Real.exp (n : ℝ))) := fun t ht ↦ by
          rw [uIcc_of_le hle] at ht
          have ht0 : t ≠ 0 := (zero_lt_one.trans_le ht.1).ne'
          exact ((Real.continuous_exp.continuousAt.comp continuousAt_neg).neg.div
            continuousAt_id ht0).continuousWithinAt
        exact hc.intervalIntegrable
      have hi2 := intervalIntegrable_log_mul_exp_neg zero_lt_one hle
      have hneg_sub : -(∫ t in (1 : ℝ)..(Real.exp (n : ℝ)), Real.exp (-t) / t) =
          ∫ t in (1 : ℝ)..(Real.exp (n : ℝ)), -Real.exp (-t) / t := by
        rw [← intervalIntegral.integral_neg]
        refine intervalIntegral.integral_congr fun t _ ↦ ?_
        ring
      rw [hsub, hneg_sub, ← intervalIntegral.integral_add hi1 hi2, hftc, Real.log_one, neg_zero,
        zero_mul, sub_zero, Real.log_exp]
    have hlim1 : Tendsto (fun n : ℕ ↦ -(∫ u in (0 : ℝ)..(n : ℝ), Real.exp (-Real.exp u)))
        atTop (𝓝 (-(∫ u in Ioi (0 : ℝ), Real.exp (-Real.exp u)))) :=
      (intervalIntegral_tendsto_integral_Ioi 0 integrableOn_exp_neg_exp_Ioi
        tendsto_natCast_atTop_atTop).neg
    have hlim2 : Tendsto
        (fun n : ℕ ↦ ∫ t in (1 : ℝ)..(Real.exp (n : ℝ)), Real.log t * Real.exp (-t))
        atTop (𝓝 (∫ t in Ioi (1 : ℝ), Real.log t * Real.exp (-t))) :=
      intervalIntegral_tendsto_integral_Ioi 1
        (integrableOn_log_mul_exp_neg_Ioi.mono_set (Ioi_subset_Ioi zero_le_one))
        (Real.tendsto_exp_atTop.comp tendsto_natCast_atTop_atTop)
    have hlim3 : Tendsto (fun n : ℕ ↦ -(n : ℝ) * Real.exp (-Real.exp (n : ℝ))) atTop (𝓝 0) := by
      have h0 : Tendsto (fun x : ℝ ↦ x ^ (1 : ℝ) * Real.exp (-1 * x)) atTop (𝓝 0) :=
        tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 1 zero_lt_one
      have h0n : Tendsto (fun n : ℕ ↦ -((n : ℝ) * Real.exp (-(n : ℝ)))) atTop (𝓝 0) := by
        simpa using ((h0.comp tendsto_natCast_atTop_atTop).congr fun n ↦ by simp).neg
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h0n tendsto_const_nhds
        (Filter.Eventually.of_forall fun n ↦ ?_) (Filter.Eventually.of_forall fun n ↦ ?_)
      · have hexp_le : Real.exp (-Real.exp (n : ℝ)) ≤ Real.exp (-(n : ℝ)) := by
          rw [Real.exp_le_exp]; linarith [Real.add_one_le_exp (n : ℝ)]
        linarith [mul_le_mul_of_nonneg_left hexp_le (Nat.cast_nonneg n)]
      · have : 0 ≤ (n : ℝ) * Real.exp (-Real.exp (n : ℝ)) := by positivity
        linarith
    have hadd' : Tendsto (fun n : ℕ ↦ -(n : ℝ) * Real.exp (-Real.exp (n : ℝ)))
        atTop (𝓝 (-(∫ u in Ioi (0 : ℝ), Real.exp (-Real.exp u)) +
          ∫ t in Ioi (1 : ℝ), Real.log t * Real.exp (-t))) :=
      (hlim1.add hlim2).congr' (by
        filter_upwards [eventually_ge_atTop 1] with n hn; exact hseq n hn)
    linarith [tendsto_nhds_unique hadd' hlim3]
  have hsplit : ∫ t in Ioi (0 : ℝ), Real.log t * Real.exp (-t) =
      (∫ t in Ioc (0 : ℝ) 1, Real.log t * Real.exp (-t)) +
        ∫ t in Ioi (1 : ℝ), Real.log t * Real.exp (-t) := by
    rw [← setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
      (integrableOn_log_mul_exp_neg_Ioi.mono_set Ioc_subset_Ioi_self)
      (integrableOn_log_mul_exp_neg_Ioi.mono_set (Ioi_subset_Ioi zero_le_one)),
      Set.Ioc_union_Ioi_eq_Ioi zero_le_one]
  rw [hleft_eq, hright_eq, Real.eulerMascheroniConstant_eq_neg_integral_log, hsplit]
  ring

end Papers.arxiv_2604_04162
