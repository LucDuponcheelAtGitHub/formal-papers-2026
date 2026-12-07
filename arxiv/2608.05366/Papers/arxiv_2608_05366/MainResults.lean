module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel M. Pellegrino, Anselmo Raposo Junior,
   "Subexponential Bohnenblust-Hille Inequalities on Finite Cyclic Groups", arXiv:2608.05366v2,
   https://arxiv.org/abs/2608.05366v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_05366.BohrRadius
public import Papers.arxiv_2608_05366.CoarseBounds

import PaperLib.Combinatorics.Enumerative.BinomialAsymptotics
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Balanced Splitting, Subexponential Bohnenblust-Hille Theorems, and Unconditional Bohr Bounds

This module formalizes Section 4.4 (`subsec:asymptotic-balance`), Section 5 (`sec:proof-main`),
Remark `rem:second-order-refinement`, Corollary `cor:total-degree`, and the unconditional
specializations of Section 6 (`sec:bohr`) of Pellegrino and Raposo (`arXiv:2608.05366`).

## Main declarations

* `splitScale`, `splitBlockSize`: optimal splitting scale `x_d = √(2γ_q d / log d)` and
  `m_d = ⌊x_d⌋` (`\label{eq:xd}`).
* `balanced_splitting`: asymptotic bounds for the hypercontractivity and binomial terms
  (`\label{lem:balanced-splitting}`).
* `subexponential_bh_int`: Theorem A (`\label{thm:main}`).
* `second_order_refinement`: refined `O_q(√(d / log d))` error term
  (`\label{rem:second-order-refinement}`).
* `subexponential_bh_deg`: Corollary A.1 (`\label{cor:total-degree}`).
* `interaction_bohr_radius_bounds_uncond`, `interaction_bohr_radius_asymptotic_uncond`,
  `bohr_complementary_regimes_uncond`, `bohr_critical_scale_uncond`: unconditional Bohr-radius
  corollaries removing `BddAbove` and subexponential hypotheses.

## Source correspondence

* `DOC-20260820-WA0036_final_black_no_ref_thanks.tex`:
  `\label{lem:balanced-splitting}`, `\label{eq:xd}`, `\label{eq:qary-HC-asymptotic}`,
  `\label{eq:qary-binomial-asymptotic}`, `\label{thm:main}`, `\label{eq:main-theorem-intro}`,
  `\label{rem:second-order-refinement}`, `\label{cor:total-degree}`,
  `\label{eq:total-degree-consequence-intro}`, `\label{thm:bohr-radius}`,
  `\label{cor:bohr-complementary-regimes}`, `\label{eq:bohr-critical-scale}`.
-/

namespace Papers.arxiv_2608_05366

public section

noncomputable section

open Finset Filter
open scoped Topology Papers.arxiv_2608_05366

/-! ### Balanced splitting (`lem:balanced-splitting`) -/

/-- Optimal splitting scale `x_d = √(2γ_q d / log d)` (`\label{eq:xd}`). -/
def splitScale (q d : ℕ) : ℝ := Real.sqrt (2 * pottsExp q * (d : ℝ) / Real.log (d : ℝ))

/-- Integer splitting block size `m_d = ⌊x_d⌋` (`\label{eq:xd}`). -/
def splitBlockSize (q d : ℕ) : ℕ := Nat.floor (splitScale q d)

lemma splitScale_def (q d : ℕ) :
    splitScale q d = Real.sqrt (2 * pottsExp q * (d : ℝ) / Real.log (d : ℝ)) := by rfl

lemma splitBlockSize_def (q d : ℕ) :
    splitBlockSize q d = Nat.floor (splitScale q d) := by rfl

private lemma tendsto_splitScale_atTop {q : ℕ} (hq : 2 ≤ q) :
    Tendsto (fun d : ℕ ↦ splitScale q d) atTop atTop := by
  have hγ : 0 < pottsExp q := pottsExp_pos hq
  have hdiv : Tendsto (fun x : ℝ ↦ (2 * pottsExp q) * (x / Real.log x)) atTop atTop := by
    have hlog_div : Tendsto (fun x : ℝ ↦ Real.log x / x) atTop (𝓝 0) :=
      (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).congr fun x ↦ by simp
    have hpos : ∀ᶠ x : ℝ in atTop, 0 < Real.log x / x := by
      filter_upwards [Filter.eventually_gt_atTop (1 : ℝ)] with x hx
      exact div_pos (Real.log_pos hx) (by linarith)
    have hinv := tendsto_inv_nhdsGT_zero.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hlog_div hpos)
    have hcon : Tendsto (fun x : ℝ ↦ x / Real.log x) atTop atTop :=
      hinv.congr fun x ↦ by simp [inv_div]
    exact hcon.const_mul_atTop (by positivity : 0 < 2 * pottsExp q)
  have hsqrt : Tendsto (fun x : ℝ ↦ Real.sqrt (2 * pottsExp q * x / Real.log x)) atTop atTop := by
    have h1 := Real.tendsto_sqrt_atTop.comp hdiv
    exact h1.congr fun x ↦ by simp only [Function.comp_def, mul_div_assoc']
  exact hsqrt.comp tendsto_natCast_atTop_atTop

private lemma log_choose_two_mul_isBigO {q : ℕ} (hq : 2 ≤ q) :
    (fun d : ℕ ↦
      Real.log (((2 * d).choose (2 * splitBlockSize q d) : ℝ)) -
        Real.sqrt (2 * pottsExp q) * Real.sqrt ((d : ℝ) * Real.log (d : ℝ)) -
        Real.sqrt (2 * pottsExp q) * Real.sqrt ((d : ℝ) / Real.log (d : ℝ)) *
          Real.log (Real.log (d : ℝ))) =O[atTop]
      (fun d : ℕ ↦ Real.sqrt ((d : ℝ) / Real.log (d : ℝ))) := by
  have hγ : 0 < pottsExp q := pottsExp_pos hq
  have hx_top : Tendsto (splitScale q) atTop atTop := tendsto_splitScale_atTop hq
  have hm_top : Tendsto (splitBlockSize q) atTop atTop := by
    refine Filter.tendsto_atTop.mpr fun B ↦ ?_
    filter_upwards [hx_top.eventually (Filter.eventually_ge_atTop ((B : ℝ) + 1))] with d hd
    rw [splitBlockSize_def]
    exact Nat.le_floor (by linarith)
  have hx_sub_m : ∀ᶠ d : ℕ in atTop,
      (splitBlockSize q d : ℝ) ≤ splitScale q d ∧
        splitScale q d < (splitBlockSize q d : ℝ) + 1 := by
    filter_upwards [hx_top.eventually (Filter.eventually_ge_atTop (0 : ℝ))] with d hd
    rw [splitBlockSize_def]
    exact ⟨Nat.floor_le hd, Nat.lt_floor_add_one _⟩
  have hm_o_d : Tendsto (fun d : ℕ ↦ (splitBlockSize q d : ℝ) / (d : ℝ)) atTop (𝓝 0) := by
    have hlogd : Tendsto (fun d : ℕ ↦ Real.log (d : ℝ) * (d : ℝ)) atTop atTop :=
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).atTop_mul_atTop₀
        tendsto_natCast_atTop_atTop
    have hinv_sq : Tendsto (fun d : ℕ ↦ (2 * pottsExp q) / (Real.log (d : ℝ) * (d : ℝ)))
        atTop (𝓝 0) := tendsto_const_nhds.div_atTop hlogd
    have hsqrt_lim :
        Tendsto (fun d : ℕ ↦ Real.sqrt ((2 * pottsExp q) / (Real.log (d : ℝ) * (d : ℝ))))
          atTop (𝓝 0) := by
      have h1 := (Real.continuous_sqrt.tendsto 0).comp hinv_sq
      simpa [Function.comp_def] using h1
    refine squeeze_zero' ?_ ?_ hsqrt_lim
    · filter_upwards with d; positivity
    · filter_upwards [hx_sub_m, Filter.eventually_ge_atTop 2] with d ⟨hmle, _⟩ hd2
      have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
      have hlog_pos : 0 < Real.log (d : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < d))
      have hdiv_sq : splitScale q d / (d : ℝ) =
          Real.sqrt ((2 * pottsExp q * (d : ℝ) / Real.log (d : ℝ)) / (d : ℝ) ^ 2) := by
        have hsq : (splitScale q d / (d : ℝ)) ^ 2 =
            (Real.sqrt ((2 * pottsExp q * (d : ℝ) / Real.log (d : ℝ)) / (d : ℝ) ^ 2)) ^ 2 := by
          rw [div_pow, splitScale_def, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
        exact (sq_eq_sq₀ (by rw [splitScale_def]; positivity) (by positivity)).mp hsq
      calc (splitBlockSize q d : ℝ) / (d : ℝ)
          ≤ splitScale q d / (d : ℝ) := div_le_div_of_nonneg_right hmle hd_pos.le
        _ = Real.sqrt ((2 * pottsExp q * (d : ℝ) / Real.log (d : ℝ)) / (d : ℝ) ^ 2) := hdiv_sq
        _ = Real.sqrt ((2 * pottsExp q) / (Real.log (d : ℝ) * (d : ℝ))) := by
            congr 1; field_simp [hd_pos.ne', hlog_pos.ne']
  have hlog3_le_d : ∀ᶠ d : ℕ in atTop, Real.log (d : ℝ) ^ 3 ≤ (d : ℝ) := by
    have hlim : Tendsto (fun d : ℕ ↦ Real.log (d : ℝ) ^ 3 / (d : ℝ)) atTop (𝓝 0) := by
      have h := (Real.tendsto_pow_log_div_mul_add_atTop 1 0 3 one_ne_zero).comp
        tendsto_natCast_atTop_atTop
      simpa only [Function.comp_def, one_mul, add_zero] using h
    filter_upwards [hlim.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1)),
      Filter.eventually_ge_atTop 1] with d hd hd1
    have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
    exact ((div_lt_one hd_pos).mp hd).le
  have hloglog_top : Tendsto (fun d : ℕ ↦ Real.log (Real.log (d : ℝ))) atTop atTop :=
    Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  let C : ℝ :=
    (2 + |Real.log (2 * pottsExp q)| + 2) * Real.sqrt (2 * pottsExp q) + 2 + 1
  refine Asymptotics.IsBigO.of_bound C ?_
  filter_upwards [hm_top.eventually (Filter.eventually_ge_atTop 2),
    hx_top.eventually (Filter.eventually_ge_atTop 4),
    hm_o_d.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)),
    hx_sub_m, hlog3_le_d,
    hloglog_top.eventually (Filter.eventually_ge_atTop (1 : ℝ)),
    Filter.eventually_ge_atTop 10] with d hm2 hx4 hrat ⟨hmle, hlt⟩ hlog3 hll hd10
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlog_pos : 0 < Real.log (d : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < d))
  have hm_pos : (0 : ℝ) < (splitBlockSize q d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hm_real : (2 : ℝ) ≤ (splitBlockSize q d : ℝ) := Nat.ofNat_le_cast.mpr hm2
  have hm_le_d : splitBlockSize q d ≤ d := by
    have h1 : (splitBlockSize q d : ℝ) < (d : ℝ) / 2 := by
      have := (div_lt_iff₀ hd_pos).mp hrat
      linarith
    exact_mod_cast (by linarith : (splitBlockSize q d : ℝ) ≤ (d : ℝ))
  have hch_pos : (0 : ℝ) < ((2 * d).choose (2 * splitBlockSize q d) : ℝ) := by
    exact_mod_cast Nat.choose_pos (by omega : 2 * splitBlockSize q d ≤ 2 * d)
  have hlo := Real.div_pow_le_choose (n := 2 * d) (k := 2 * splitBlockSize q d)
    (by omega) (by omega)
  have hhi := Real.choose_le_exp_mul_div_pow (2 * d) (k := 2 * splitBlockSize q d) (by omega)
  have hlog_lo := Real.log_le_log (by positivity) hlo
  have hlog_hi := Real.log_le_log hch_pos hhi
  have hcast_n : ((2 * d : ℕ) : ℝ) = 2 * (d : ℝ) := by push_cast; ring
  have hcast_k : ((2 * splitBlockSize q d : ℕ) : ℝ) = 2 * (splitBlockSize q d : ℝ) := by
    push_cast; ring
  rw [Real.log_pow, hcast_n, hcast_k,
    show 2 * (d : ℝ) / (2 * (splitBlockSize q d : ℝ)) = (d : ℝ) / (splitBlockSize q d : ℝ) by
      field_simp [hm_pos.ne'],
    Real.log_div hd_pos.ne' hm_pos.ne'] at hlog_lo
  rw [Real.log_pow, hcast_n, hcast_k,
    show Real.exp 1 * (2 * (d : ℝ)) / (2 * (splitBlockSize q d : ℝ)) =
      Real.exp 1 * ((d : ℝ) / (splitBlockSize q d : ℝ)) by field_simp [hm_pos.ne'],
    Real.log_mul (Real.exp_pos 1).ne' (div_pos hd_pos hm_pos).ne', Real.log_exp,
    Real.log_div hd_pos.ne' hm_pos.ne'] at hlog_hi
  have hlog_ch_abs :
      |Real.log (((2 * d).choose (2 * splitBlockSize q d) : ℝ)) -
        2 * (splitBlockSize q d : ℝ) * (Real.log (d : ℝ) - Real.log (splitBlockSize q d : ℝ))| ≤
        2 * (splitBlockSize q d : ℝ) := by
    rw [abs_le]
    constructor <;> linarith [hlog_lo, hlog_hi]
  have hx_sq : splitScale q d ^ 2 = 2 * pottsExp q * (d : ℝ) / Real.log (d : ℝ) := by
    rw [splitScale_def, Real.sq_sqrt (by positivity)]
  have hlog_x : Real.log (splitScale q d) =
      (Real.log (2 * pottsExp q) + Real.log (d : ℝ) - Real.log (Real.log (d : ℝ))) / 2 := by
    have h1 : 2 * Real.log (splitScale q d) = Real.log (splitScale q d ^ 2) := by
      rw [Real.log_pow]; norm_num
    rw [hx_sq, Real.log_div (by positivity) hlog_pos.ne',
      Real.log_mul (by positivity) hd_pos.ne'] at h1
    linarith
  have hxm_diff : |Real.log (splitScale q d) - Real.log (splitBlockSize q d : ℝ)| ≤ 1 := by
    have h1 : Real.log (splitBlockSize q d : ℝ) ≤ Real.log (splitScale q d) :=
      Real.log_le_log hm_pos hmle
    have h2 : Real.log (splitScale q d) - Real.log (splitBlockSize q d : ℝ) =
        Real.log (splitScale q d / (splitBlockSize q d : ℝ)) :=
      (Real.log_div (by linarith) hm_pos.ne').symm
    have hrat_x : splitScale q d / (splitBlockSize q d : ℝ) ≤ 2 := by
      rw [div_le_iff₀ hm_pos]
      linarith
    have h3 : Real.log (splitScale q d / (splitBlockSize q d : ℝ)) ≤ Real.log 2 :=
      Real.log_le_log (div_pos (by linarith) hm_pos) hrat_x
    have hlog2_1 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
    rw [abs_of_nonneg (by linarith)]
    linarith
  have hlog_m_diff :
      |(Real.log (d : ℝ) - Real.log (Real.log (d : ℝ))) / 2 - Real.log (splitBlockSize q d : ℝ)| ≤
        (|Real.log (2 * pottsExp q)| / 2 + 1) := by
    have hid : (Real.log (d : ℝ) - Real.log (Real.log (d : ℝ))) / 2 -
          Real.log (splitBlockSize q d : ℝ) =
        (Real.log (splitScale q d) - Real.log (splitBlockSize q d : ℝ)) -
          Real.log (2 * pottsExp q) / 2 := by
      rw [hlog_x]; ring
    rw [hid]
    calc |(Real.log (splitScale q d) - Real.log (splitBlockSize q d : ℝ)) -
            Real.log (2 * pottsExp q) / 2|
        ≤ |Real.log (splitScale q d) - Real.log (splitBlockSize q d : ℝ)| +
            |Real.log (2 * pottsExp q) / 2| := abs_sub _ _
      _ = |Real.log (splitScale q d) - Real.log (splitBlockSize q d : ℝ)| +
            |Real.log (2 * pottsExp q)| / 2 := by
          rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      _ ≤ 1 + |Real.log (2 * pottsExp q)| / 2 := by linarith
      _ = |Real.log (2 * pottsExp q)| / 2 + 1 := by ring
  have hsplit_d : Real.sqrt (2 * pottsExp q) * Real.sqrt ((d : ℝ) * Real.log (d : ℝ)) =
      splitScale q d * Real.log (d : ℝ) := by
    have hsq : (Real.sqrt (2 * pottsExp q) * Real.sqrt ((d : ℝ) * Real.log (d : ℝ))) ^ 2 =
        (splitScale q d * Real.log (d : ℝ)) ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity),
        splitScale_def, Real.sq_sqrt (by positivity)]
      field_simp [hlog_pos.ne']
    exact (sq_eq_sq₀ (by positivity) (by positivity)).mp hsq
  have hsplit_s : splitScale q d =
      Real.sqrt (2 * pottsExp q) * Real.sqrt ((d : ℝ) / Real.log (d : ℝ)) := by
    rw [splitScale_def, show 2 * pottsExp q * (d : ℝ) / Real.log (d : ℝ) =
      (2 * pottsExp q) * ((d : ℝ) / Real.log (d : ℝ)) by ring, Real.sqrt_mul (by positivity)]
  have hm_target :
      |2 * (splitBlockSize q d : ℝ) * (Real.log (d : ℝ) / 2) -
        Real.sqrt (2 * pottsExp q) * Real.sqrt ((d : ℝ) * Real.log (d : ℝ))| ≤
        Real.log (d : ℝ) := by
    rw [hsplit_d]
    have heq : 2 * (splitBlockSize q d : ℝ) * (Real.log (d : ℝ) / 2) -
          splitScale q d * Real.log (d : ℝ) =
        ((splitBlockSize q d : ℝ) - splitScale q d) * Real.log (d : ℝ) := by ring
    rw [heq, abs_mul, abs_of_pos hlog_pos]
    have hdiff1 : |(splitBlockSize q d : ℝ) - splitScale q d| ≤ 1 := by
      rw [abs_le]; constructor <;> linarith
    nlinarith [hlog_pos]
  have hm_loglog :
      |(splitBlockSize q d : ℝ) * Real.log (Real.log (d : ℝ)) -
        Real.sqrt (2 * pottsExp q) * Real.sqrt ((d : ℝ) / Real.log (d : ℝ)) *
          Real.log (Real.log (d : ℝ))| ≤ Real.log (Real.log (d : ℝ)) := by
    have hid : (splitBlockSize q d : ℝ) * Real.log (Real.log (d : ℝ)) -
          Real.sqrt (2 * pottsExp q) * Real.sqrt ((d : ℝ) / Real.log (d : ℝ)) *
            Real.log (Real.log (d : ℝ)) =
        ((splitBlockSize q d : ℝ) - splitScale q d) * Real.log (Real.log (d : ℝ)) := by
      rw [← hsplit_s]; ring
    have hll_pos : 0 < Real.log (Real.log (d : ℝ)) := by linarith
    rw [hid, abs_mul, abs_of_pos hll_pos]
    have hdiff1 : |(splitBlockSize q d : ℝ) - splitScale q d| ≤ 1 := by
      rw [abs_le]; constructor <;> linarith
    exact mul_le_of_le_one_left hll_pos.le hdiff1
  have hlog_le_sqrt : Real.log (d : ℝ) ≤ Real.sqrt ((d : ℝ) / Real.log (d : ℝ)) := by
    have hsq : Real.log (d : ℝ) ^ 2 ≤ (d : ℝ) / Real.log (d : ℝ) := by
      rw [le_div_iff₀ hlog_pos]
      simpa [pow_succ] using hlog3
    calc Real.log (d : ℝ) = Real.sqrt (Real.log (d : ℝ) ^ 2) := (Real.sqrt_sq hlog_pos.le).symm
      _ ≤ Real.sqrt ((d : ℝ) / Real.log (d : ℝ)) := Real.sqrt_le_sqrt hsq
  have hloglog_le_sqrt : Real.log (Real.log (d : ℝ)) ≤ Real.sqrt ((d : ℝ) / Real.log (d : ℝ)) := by
    have h1 : Real.log (Real.log (d : ℝ)) ≤ Real.log (d : ℝ) := by
      linarith [Real.log_le_sub_one_of_pos hlog_pos]
    exact h1.trans hlog_le_sqrt
  have hbig :
      Real.log (((2 * d).choose (2 * splitBlockSize q d) : ℝ)) -
        Real.sqrt (2 * pottsExp q) * Real.sqrt ((d : ℝ) * Real.log (d : ℝ)) -
        Real.sqrt (2 * pottsExp q) * Real.sqrt ((d : ℝ) / Real.log (d : ℝ)) *
          Real.log (Real.log (d : ℝ)) =
      (Real.log (((2 * d).choose (2 * splitBlockSize q d) : ℝ)) -
        2 * (splitBlockSize q d : ℝ) * (Real.log (d : ℝ) - Real.log (splitBlockSize q d : ℝ))) +
      2 * (splitBlockSize q d : ℝ) * ((Real.log (d : ℝ) - Real.log (Real.log (d : ℝ))) / 2 -
        Real.log (splitBlockSize q d : ℝ)) +
      ((splitBlockSize q d : ℝ) * Real.log (Real.log (d : ℝ)) -
        Real.sqrt (2 * pottsExp q) * Real.sqrt ((d : ℝ) / Real.log (d : ℝ)) *
          Real.log (Real.log (d : ℝ))) +
      (2 * (splitBlockSize q d : ℝ) * (Real.log (d : ℝ) / 2) -
        Real.sqrt (2 * pottsExp q) * Real.sqrt ((d : ℝ) * Real.log (d : ℝ))) := by ring
  let B : ℝ := Real.sqrt ((d : ℝ) / Real.log (d : ℝ))
  have hB_nn : 0 ≤ B := Real.sqrt_nonneg _
  have hm_le_B : (splitBlockSize q d : ℝ) ≤ Real.sqrt (2 * pottsExp q) * B := by
    calc (splitBlockSize q d : ℝ) ≤ splitScale q d := hmle
      _ = Real.sqrt (2 * pottsExp q) * B := hsplit_s
  have hterm1 :
      |Real.log (((2 * d).choose (2 * splitBlockSize q d) : ℝ)) -
        2 * (splitBlockSize q d : ℝ) * (Real.log (d : ℝ) - Real.log (splitBlockSize q d : ℝ))| ≤
        2 * Real.sqrt (2 * pottsExp q) * B := by
    linarith [hlog_ch_abs, hm_le_B]
  have hterm2 :
      |2 * (splitBlockSize q d : ℝ) * ((Real.log (d : ℝ) - Real.log (Real.log (d : ℝ))) / 2 -
        Real.log (splitBlockSize q d : ℝ))| ≤
        (|Real.log (2 * pottsExp q)| + 2) * Real.sqrt (2 * pottsExp q) * B := by
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos hm_pos]
    calc 2 * (splitBlockSize q d : ℝ) *
          |(Real.log (d : ℝ) - Real.log (Real.log (d : ℝ))) / 2 -
            Real.log (splitBlockSize q d : ℝ)|
        ≤ 2 * (Real.sqrt (2 * pottsExp q) * B) * (|Real.log (2 * pottsExp q)| / 2 + 1) := by
          gcongr
      _ = (|Real.log (2 * pottsExp q)| + 2) * Real.sqrt (2 * pottsExp q) * B := by ring
  rw [Real.norm_eq_abs, Real.norm_of_nonneg hB_nn, hbig]
  calc |(Real.log (((2 * d).choose (2 * splitBlockSize q d) : ℝ)) -
          2 * (splitBlockSize q d : ℝ) * (Real.log (d : ℝ) - Real.log (splitBlockSize q d : ℝ))) +
        2 * (splitBlockSize q d : ℝ) * ((Real.log (d : ℝ) - Real.log (Real.log (d : ℝ))) / 2 -
          Real.log (splitBlockSize q d : ℝ)) +
        ((splitBlockSize q d : ℝ) * Real.log (Real.log (d : ℝ)) -
          Real.sqrt (2 * pottsExp q) * Real.sqrt ((d : ℝ) / Real.log (d : ℝ)) *
            Real.log (Real.log (d : ℝ))) +
        (2 * (splitBlockSize q d : ℝ) * (Real.log (d : ℝ) / 2) -
          Real.sqrt (2 * pottsExp q) * Real.sqrt ((d : ℝ) * Real.log (d : ℝ)))|
      ≤ |Real.log (((2 * d).choose (2 * splitBlockSize q d) : ℝ)) -
          2 * (splitBlockSize q d : ℝ) * (Real.log (d : ℝ) - Real.log (splitBlockSize q d : ℝ))| +
        |2 * (splitBlockSize q d : ℝ) * ((Real.log (d : ℝ) - Real.log (Real.log (d : ℝ))) / 2 -
          Real.log (splitBlockSize q d : ℝ))| +
        |(splitBlockSize q d : ℝ) * Real.log (Real.log (d : ℝ)) -
          Real.sqrt (2 * pottsExp q) * Real.sqrt ((d : ℝ) / Real.log (d : ℝ)) *
            Real.log (Real.log (d : ℝ))| +
        |2 * (splitBlockSize q d : ℝ) * (Real.log (d : ℝ) / 2) -
          Real.sqrt (2 * pottsExp q) * Real.sqrt ((d : ℝ) * Real.log (d : ℝ))| := by
          have h1 := abs_add_le
            (Real.log (((2 * d).choose (2 * splitBlockSize q d) : ℝ)) -
              2 * (splitBlockSize q d : ℝ) *
                (Real.log (d : ℝ) - Real.log (splitBlockSize q d : ℝ)) +
              2 * (splitBlockSize q d : ℝ) *
                ((Real.log (d : ℝ) - Real.log (Real.log (d : ℝ))) / 2 -
                  Real.log (splitBlockSize q d : ℝ)) +
              ((splitBlockSize q d : ℝ) * Real.log (Real.log (d : ℝ)) -
                Real.sqrt (2 * pottsExp q) * Real.sqrt ((d : ℝ) / Real.log (d : ℝ)) *
                  Real.log (Real.log (d : ℝ))))
            (2 * (splitBlockSize q d : ℝ) * (Real.log (d : ℝ) / 2) -
              Real.sqrt (2 * pottsExp q) * Real.sqrt ((d : ℝ) * Real.log (d : ℝ)))
          have h2 := abs_add_le
            (Real.log (((2 * d).choose (2 * splitBlockSize q d) : ℝ)) -
              2 * (splitBlockSize q d : ℝ) *
                (Real.log (d : ℝ) - Real.log (splitBlockSize q d : ℝ)) +
              2 * (splitBlockSize q d : ℝ) *
                ((Real.log (d : ℝ) - Real.log (Real.log (d : ℝ))) / 2 -
                  Real.log (splitBlockSize q d : ℝ)))
            ((splitBlockSize q d : ℝ) * Real.log (Real.log (d : ℝ)) -
              Real.sqrt (2 * pottsExp q) * Real.sqrt ((d : ℝ) / Real.log (d : ℝ)) *
                Real.log (Real.log (d : ℝ)))
          have h3 := abs_add_le
            (Real.log (((2 * d).choose (2 * splitBlockSize q d) : ℝ)) -
              2 * (splitBlockSize q d : ℝ) *
                (Real.log (d : ℝ) - Real.log (splitBlockSize q d : ℝ)))
            (2 * (splitBlockSize q d : ℝ) *
              ((Real.log (d : ℝ) - Real.log (Real.log (d : ℝ))) / 2 -
                Real.log (splitBlockSize q d : ℝ)))
          linarith
    _ ≤ 2 * Real.sqrt (2 * pottsExp q) * B +
          (|Real.log (2 * pottsExp q)| + 2) * Real.sqrt (2 * pottsExp q) * B +
          B + B := by
          linarith [hterm1, hterm2, hm_loglog, hm_target, hloglog_le_sqrt, hlog_le_sqrt]
    _ ≤ C * B := by
          dsimp only [C]
          nlinarith [hB_nn]

/-- **Balanced splitting** (`\label{lem:balanced-splitting}`, `\label{eq:xd}`,
`\label{eq:qary-HC-asymptotic}`, `\label{eq:qary-binomial-asymptotic}`):
for `q ≥ 2` and `m_d = ⌊√(2γ_q d / log d)⌋`, `m_d → ∞`, `m_d = o(d)`, and as `d → ∞`,
1. `γ_q (d - m_d) log ((m_d + 1)/(m_d - 1)) - √(2γ_q) √(d log d)` is bounded above by `O_q(log d)`;
2. `log choose (2d) (2 m_d) - √(2γ_q) √(d log d) = O_q(√(d / log d) log log d)`. -/
theorem balanced_splitting {q : ℕ} (hq : 2 ≤ q) :
    Tendsto (splitBlockSize q) atTop atTop ∧
    Tendsto (fun d : ℕ ↦ (splitBlockSize q d : ℝ) / (d : ℝ)) atTop (𝓝 0) ∧
    (∃ C : ℝ, 0 < C ∧ ∀ᶠ d : ℕ in atTop,
      pottsExp q * ((d : ℝ) - (splitBlockSize q d : ℝ)) *
          Real.log (((splitBlockSize q d : ℝ) + 1) / ((splitBlockSize q d : ℝ) - 1)) -
        Real.sqrt (2 * pottsExp q) * Real.sqrt ((d : ℝ) * Real.log (d : ℝ)) ≤
          C * Real.log (d : ℝ)) ∧
    ((fun d : ℕ ↦ Real.log (((2 * d).choose (2 * splitBlockSize q d) : ℝ)) -
        Real.sqrt (2 * pottsExp q) * Real.sqrt ((d : ℝ) * Real.log (d : ℝ))) =O[atTop]
      (fun d : ℕ ↦ Real.sqrt ((d : ℝ) / Real.log (d : ℝ)) * Real.log (Real.log (d : ℝ)))) := by
  have hγ : 0 < pottsExp q := pottsExp_pos hq
  have hx_top : Tendsto (splitScale q) atTop atTop := tendsto_splitScale_atTop hq
  have hm_top : Tendsto (splitBlockSize q) atTop atTop := by
    refine Filter.tendsto_atTop.mpr fun B ↦ ?_
    filter_upwards [hx_top.eventually (Filter.eventually_ge_atTop ((B : ℝ) + 1))] with d hd
    rw [splitBlockSize_def]
    exact Nat.le_floor (by linarith)
  have hx_sub_m : ∀ᶠ d : ℕ in atTop,
      (splitBlockSize q d : ℝ) ≤ splitScale q d ∧
        splitScale q d < (splitBlockSize q d : ℝ) + 1 := by
    filter_upwards [hx_top.eventually (Filter.eventually_ge_atTop (0 : ℝ))] with d hd
    rw [splitBlockSize_def]
    exact ⟨Nat.floor_le hd, Nat.lt_floor_add_one _⟩
  have hm_o_d : Tendsto (fun d : ℕ ↦ (splitBlockSize q d : ℝ) / (d : ℝ)) atTop (𝓝 0) := by
    have hlogd : Tendsto (fun d : ℕ ↦ Real.log (d : ℝ) * (d : ℝ)) atTop atTop :=
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).atTop_mul_atTop₀
        tendsto_natCast_atTop_atTop
    have hinv_sq : Tendsto (fun d : ℕ ↦ (2 * pottsExp q) / (Real.log (d : ℝ) * (d : ℝ)))
        atTop (𝓝 0) := tendsto_const_nhds.div_atTop hlogd
    have hsqrt_lim :
        Tendsto (fun d : ℕ ↦ Real.sqrt ((2 * pottsExp q) / (Real.log (d : ℝ) * (d : ℝ))))
          atTop (𝓝 0) := by
      have h1 := (Real.continuous_sqrt.tendsto 0).comp hinv_sq
      simpa [Function.comp_def] using h1
    refine squeeze_zero' ?_ ?_ hsqrt_lim
    · filter_upwards with d; positivity
    · filter_upwards [hx_sub_m, Filter.eventually_ge_atTop 2] with d ⟨hmle, _⟩ hd2
      have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
      have hlog_pos : 0 < Real.log (d : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < d))
      have hdiv_sq : splitScale q d / (d : ℝ) =
          Real.sqrt ((2 * pottsExp q * (d : ℝ) / Real.log (d : ℝ)) / (d : ℝ) ^ 2) := by
        have hsq : (splitScale q d / (d : ℝ)) ^ 2 =
            (Real.sqrt ((2 * pottsExp q * (d : ℝ) / Real.log (d : ℝ)) / (d : ℝ) ^ 2)) ^ 2 := by
          rw [div_pow, splitScale_def, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
        exact (sq_eq_sq₀ (by rw [splitScale_def]; positivity) (by positivity)).mp hsq
      calc (splitBlockSize q d : ℝ) / (d : ℝ)
          ≤ splitScale q d / (d : ℝ) := div_le_div_of_nonneg_right hmle hd_pos.le
        _ = Real.sqrt ((2 * pottsExp q * (d : ℝ) / Real.log (d : ℝ)) / (d : ℝ) ^ 2) := hdiv_sq
        _ = Real.sqrt ((2 * pottsExp q) / (Real.log (d : ℝ) * (d : ℝ))) := by
            congr 1; field_simp [hd_pos.ne', hlog_pos.ne']
  have hHC_bound : ∃ C : ℝ, 0 < C ∧ ∀ᶠ d : ℕ in atTop,
      pottsExp q * ((d : ℝ) - (splitBlockSize q d : ℝ)) *
          Real.log (((splitBlockSize q d : ℝ) + 1) / ((splitBlockSize q d : ℝ) - 1)) -
        Real.sqrt (2 * pottsExp q) * Real.sqrt ((d : ℝ) * Real.log (d : ℝ)) ≤
          C * Real.log (d : ℝ) := by
    refine ⟨4, by norm_num, ?_⟩
    filter_upwards [hm_top.eventually (Filter.eventually_ge_atTop 4),
      hx_top.eventually (Filter.eventually_ge_atTop 4),
      hx_sub_m, Filter.eventually_ge_atTop 3] with d hm4 hx4 ⟨hmle, hlt⟩ hd3
    have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
    have hlog_pos : 0 < Real.log (d : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < d))
    have hm_real : (4 : ℝ) ≤ (splitBlockSize q d : ℝ) := Nat.ofNat_le_cast.mpr hm4
    have hm1_pos : 0 < (splitBlockSize q d : ℝ) - 1 := by linarith
    have hratio : ((splitBlockSize q d : ℝ) + 1) / ((splitBlockSize q d : ℝ) - 1) =
        1 + 2 / ((splitBlockSize q d : ℝ) - 1) := by
      field_simp [hm1_pos.ne']; ring
    have hlog_est : Real.log (((splitBlockSize q d : ℝ) + 1) / ((splitBlockSize q d : ℝ) - 1)) ≤
        2 / ((splitBlockSize q d : ℝ) - 1) := by
      have hpos_arg : 0 < ((splitBlockSize q d : ℝ) + 1) / ((splitBlockSize q d : ℝ) - 1) :=
        div_pos (by linarith) hm1_pos
      have h := Real.log_le_sub_one_of_pos hpos_arg
      rw [hratio] at h
      calc Real.log (((splitBlockSize q d : ℝ) + 1) / ((splitBlockSize q d : ℝ) - 1))
          = Real.log (1 + 2 / ((splitBlockSize q d : ℝ) - 1)) := by rw [hratio]
        _ ≤ 1 + 2 / ((splitBlockSize q d : ℝ) - 1) - 1 := h
        _ = 2 / ((splitBlockSize q d : ℝ) - 1) := by ring
    have hx_eq : splitScale q d ^ 2 = 2 * pottsExp q * (d : ℝ) / Real.log (d : ℝ) := by
      rw [splitScale_def, Real.sq_sqrt (by positivity)]
    have hm1_lower : splitScale q d / 2 ≤ (splitBlockSize q d : ℝ) - 1 := by linarith
    have hinv_diff : 1 / ((splitBlockSize q d : ℝ) - 1) - 1 / splitScale q d ≤
        4 / (splitScale q d ^ 2) := by
      have h1 : 1 / ((splitBlockSize q d : ℝ) - 1) - 1 / splitScale q d =
          (splitScale q d - ((splitBlockSize q d : ℝ) - 1)) /
            (((splitBlockSize q d : ℝ) - 1) * splitScale q d) := by
        field_simp [hm1_pos.ne', (by linarith : 0 < splitScale q d)]
      rw [h1]
      have hnum : splitScale q d - ((splitBlockSize q d : ℝ) - 1) ≤ 2 := by linarith
      have hden : splitScale q d ^ 2 / 2 ≤ ((splitBlockSize q d : ℝ) - 1) * splitScale q d := by
        calc splitScale q d ^ 2 / 2 = (splitScale q d / 2) * splitScale q d := by ring
          _ ≤ ((splitBlockSize q d : ℝ) - 1) * splitScale q d :=
              mul_le_mul_of_nonneg_right hm1_lower (by linarith)
      calc (splitScale q d - ((splitBlockSize q d : ℝ) - 1)) /
              (((splitBlockSize q d : ℝ) - 1) * splitScale q d)
          ≤ 2 / (splitScale q d ^ 2 / 2) :=
            div_le_div₀ (by norm_num) hnum (by positivity) hden
        _ = 4 / splitScale q d ^ 2 := by ring
    have hd_sub_le : (d : ℝ) - (splitBlockSize q d : ℝ) ≤ (d : ℝ) := by linarith
    have hmain_eq : 2 * pottsExp q * (d : ℝ) / splitScale q d =
        Real.sqrt (2 * pottsExp q) * Real.sqrt ((d : ℝ) * Real.log (d : ℝ)) := by
      have hx_pos : 0 < splitScale q d := by linarith
      have hsq : (2 * pottsExp q * (d : ℝ) / splitScale q d) ^ 2 =
          (Real.sqrt (2 * pottsExp q) * Real.sqrt ((d : ℝ) * Real.log (d : ℝ))) ^ 2 := by
        rw [div_pow, hx_eq]
        conv_rhs =>
          rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
        field_simp [hγ.ne', hlog_pos.ne', hd_pos.ne']
      exact (sq_eq_sq₀ (by positivity) (by positivity)).mp hsq
    calc pottsExp q * ((d : ℝ) - (splitBlockSize q d : ℝ)) *
            Real.log (((splitBlockSize q d : ℝ) + 1) / ((splitBlockSize q d : ℝ) - 1)) -
          Real.sqrt (2 * pottsExp q) * Real.sqrt ((d : ℝ) * Real.log (d : ℝ))
        ≤ pottsExp q * (d : ℝ) * (2 / ((splitBlockSize q d : ℝ) - 1)) -
            Real.sqrt (2 * pottsExp q) * Real.sqrt ((d : ℝ) * Real.log (d : ℝ)) := by
          have hlog_nn : 0 ≤ Real.log (((splitBlockSize q d : ℝ) + 1) /
              ((splitBlockSize q d : ℝ) - 1)) := by
            refine Real.log_nonneg ?_
            rw [le_div_iff₀ hm1_pos]
            linarith
          have hprod1 : pottsExp q * ((d : ℝ) - (splitBlockSize q d : ℝ)) ≤ pottsExp q * (d : ℝ) :=
            mul_le_mul_of_nonneg_left hd_sub_le hγ.le
          have hmul1 : pottsExp q * ((d : ℝ) - (splitBlockSize q d : ℝ)) *
              Real.log (((splitBlockSize q d : ℝ) + 1) / ((splitBlockSize q d : ℝ) - 1)) ≤
              pottsExp q * (d : ℝ) *
                Real.log (((splitBlockSize q d : ℝ) + 1) / ((splitBlockSize q d : ℝ) - 1)) :=
            mul_le_mul_of_nonneg_right hprod1 hlog_nn
          have hmul2 : pottsExp q * (d : ℝ) *
              Real.log (((splitBlockSize q d : ℝ) + 1) / ((splitBlockSize q d : ℝ) - 1)) ≤
              pottsExp q * (d : ℝ) * (2 / ((splitBlockSize q d : ℝ) - 1)) :=
            mul_le_mul_of_nonneg_left hlog_est (by positivity)
          linarith [hmul1, hmul2]
      _ = 2 * pottsExp q * (d : ℝ) * (1 / ((splitBlockSize q d : ℝ) - 1) - 1 / splitScale q d) := by
          rw [← hmain_eq]; ring
      _ ≤ 2 * pottsExp q * (d : ℝ) * (4 / splitScale q d ^ 2) :=
          mul_le_mul_of_nonneg_left hinv_diff (by positivity)
      _ = (4 : ℝ) * Real.log (d : ℝ) := by
          rw [hx_eq]; field_simp [hγ.ne', hlog_pos.ne']
  have hbinom_O :
      (fun d : ℕ ↦ Real.log (((2 * d).choose (2 * splitBlockSize q d) : ℝ)) -
          Real.sqrt (2 * pottsExp q) * Real.sqrt ((d : ℝ) * Real.log (d : ℝ))) =O[atTop]
        (fun d : ℕ ↦ Real.sqrt ((d : ℝ) / Real.log (d : ℝ)) * Real.log (Real.log (d : ℝ))) := by
    have hloglog_top : Tendsto (fun d : ℕ ↦ Real.log (Real.log (d : ℝ))) atTop atTop :=
      Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
    have hrem := log_choose_two_mul_isBigO hq
    have hmain_term :
        (fun d : ℕ ↦ Real.sqrt (2 * pottsExp q) * Real.sqrt ((d : ℝ) / Real.log (d : ℝ)) *
          Real.log (Real.log (d : ℝ))) =O[atTop]
        (fun d : ℕ ↦ Real.sqrt ((d : ℝ) / Real.log (d : ℝ)) * Real.log (Real.log (d : ℝ))) := by
      refine Asymptotics.IsBigO.of_bound (Real.sqrt (2 * pottsExp q)) ?_
      filter_upwards with d
      rw [Real.norm_eq_abs, Real.norm_eq_abs, mul_assoc, abs_mul,
        abs_of_nonneg (Real.sqrt_nonneg _)]
    have hrem_scaled :
        (fun d : ℕ ↦
          Real.log (((2 * d).choose (2 * splitBlockSize q d) : ℝ)) -
            Real.sqrt (2 * pottsExp q) * Real.sqrt ((d : ℝ) * Real.log (d : ℝ)) -
            Real.sqrt (2 * pottsExp q) * Real.sqrt ((d : ℝ) / Real.log (d : ℝ)) *
              Real.log (Real.log (d : ℝ))) =O[atTop]
        (fun d : ℕ ↦ Real.sqrt ((d : ℝ) / Real.log (d : ℝ)) * Real.log (Real.log (d : ℝ))) := by
      obtain ⟨C₀, hC₀⟩ := hrem.bound
      refine Asymptotics.IsBigO.of_bound (max C₀ 0) ?_
      filter_upwards [hC₀, hloglog_top.eventually (Filter.eventually_ge_atTop (1 : ℝ)),
        Filter.eventually_ge_atTop 3] with d hd hll hd3
      have hlog_pos : 0 < Real.log (d : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < d))
      rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)] at hd
      rw [Real.norm_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) (by linarith))]
      calc ‖_‖ ≤ C₀ * Real.sqrt ((d : ℝ) / Real.log (d : ℝ)) := hd
        _ ≤ max C₀ 0 * Real.sqrt ((d : ℝ) / Real.log (d : ℝ)) :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.sqrt_nonneg _)
        _ ≤ max C₀ 0 * (Real.sqrt ((d : ℝ) / Real.log (d : ℝ)) * Real.log (Real.log (d : ℝ))) := by
            refine mul_le_mul_of_nonneg_left ?_ (le_max_right _ _)
            exact le_mul_of_one_le_right (Real.sqrt_nonneg _) hll
    simpa [sub_add_cancel] using hrem_scaled.add hmain_term
  exact ⟨hm_top, hm_o_d, hHC_bound, hbinom_O⟩

/-! ### Theorem A (`thm:main`), second-order refinement, and Corollary A.1 (`cor:total-degree`) -/

private lemma bh_int_refined_upper {q : ℕ} [NeZero q] (hq : 2 ≤ q) :
    ∃ E : ℕ → ℝ,
      (E =O[atTop] (fun d : ℕ ↦ Real.sqrt ((d : ℝ) / Real.log (d : ℝ)))) ∧
      (∀ᶠ d : ℕ in atTop,
        bhInt d q ≤
          Real.exp (subexpConst q * Real.sqrt ((d : ℝ) * Real.log (d : ℝ)) +
            (subexpConst q / 2) * Real.sqrt ((d : ℝ) / Real.log (d : ℝ)) *
              Real.log (Real.log (d : ℝ)) + E d)) := by
  have hγ : 0 < pottsExp q := pottsExp_pos hq
  obtain ⟨hm_top, hm_o_d, ⟨C_HC, hCHC_pos, hHC⟩, _⟩ := balanced_splitting hq
  have hbinom := log_choose_two_mul_isBigO hq
  obtain ⟨C_bin, hCbin⟩ := hbinom.bound
  obtain ⟨_, hcoarse_O⟩ := coarse_exponential_bound hq
  obtain ⟨C_cr, hCcr⟩ := hcoarse_O.bound
  have hc_eq : subexpConst q = 2 * Real.sqrt (2 * pottsExp q) := subexpConst_def q
  have hc_half : subexpConst q / 2 = Real.sqrt (2 * pottsExp q) := by rw [hc_eq]; ring
  let E : ℕ → ℝ := fun d ↦ Real.log (bhInt d q) -
    (subexpConst q * Real.sqrt ((d : ℝ) * Real.log (d : ℝ)) +
      (subexpConst q / 2) * Real.sqrt ((d : ℝ) / Real.log (d : ℝ)) *
        Real.log (Real.log (d : ℝ)))
  have hlog3_le_d : ∀ᶠ d : ℕ in atTop, Real.log (d : ℝ) ^ 3 ≤ (d : ℝ) := by
    have hlim : Tendsto (fun d : ℕ ↦ Real.log (d : ℝ) ^ 3 / (d : ℝ)) atTop (𝓝 0) := by
      have h := (Real.tendsto_pow_log_div_mul_add_atTop 1 0 3 one_ne_zero).comp
        tendsto_natCast_atTop_atTop
      simpa only [Function.comp_def, one_mul, add_zero] using h
    filter_upwards [hlim.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1)),
      Filter.eventually_ge_atTop 1] with d hd hd1
    have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
    exact ((div_lt_one hd_pos).mp hd).le
  have hx_top : Tendsto (splitScale q) atTop atTop := tendsto_splitScale_atTop hq
  have hx_sub_m : ∀ᶠ d : ℕ in atTop,
      (splitBlockSize q d : ℝ) ≤ splitScale q d := by
    filter_upwards [hx_top.eventually (Filter.eventually_ge_atTop (0 : ℝ))] with d hd
    rw [splitBlockSize_def]
    exact Nat.floor_le hd
  have hE_upper : ∀ᶠ d : ℕ in atTop,
      E d ≤ (max C_cr 0 * Real.sqrt (2 * pottsExp q) + C_HC + max C_bin 0) *
        Real.sqrt ((d : ℝ) / Real.log (d : ℝ)) := by
    filter_upwards [hm_top.eventually (Filter.eventually_ge_atTop 2),
      hm_o_d.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)),
      hHC, hCbin, hm_top.eventually hCcr, hx_sub_m, hlog3_le_d,
      Filter.eventually_ge_atTop 10] with d hm2 hrat hhc hbin hcr hmle hlog3 hd10
    have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
    have hlog_pos : 0 < Real.log (d : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < d))
    have hm_pos : (0 : ℝ) < (splitBlockSize q d : ℝ) := Nat.cast_pos.mpr (by omega)
    have h2md : 2 * splitBlockSize q d ≤ d := by
      have : (splitBlockSize q d : ℝ) / (d : ℝ) < 1 / 2 := hrat
      have h1 : 2 * (splitBlockSize q d : ℝ) < (d : ℝ) := by
        have := (div_lt_iff₀ hd_pos).mp this
        linarith
      exact_mod_cast h1.le
    have hrec := exact_recursion hq hm2 h2md
    have hm1 : 1 ≤ splitBlockSize q d := by omega
    have hd1 : 1 ≤ d := by omega
    have hBm_ge1 : 1 ≤ bhInt (splitBlockSize q d) q := by
      rw [bhInt_def]
      exact le_csSup (bddAbove_bhIntRatios hq hm1) (one_mem_bhIntRatios hm1)
    have hBd_ge1 : 1 ≤ bhInt d q := by
      rw [bhInt_def]
      exact le_csSup (bddAbove_bhIntRatios hq hd1) (one_mem_bhIntRatios hd1)
    have hBm_pos : 0 < bhInt (splitBlockSize q d) q := lt_of_lt_of_le zero_lt_one hBm_ge1
    have hBd_pos : 0 < bhInt d q := lt_of_lt_of_le zero_lt_one hBd_ge1
    have hm_real : (2 : ℝ) ≤ (splitBlockSize q d : ℝ) := Nat.ofNat_le_cast.mpr hm2
    have hbase_pos : 0 < ((splitBlockSize q d : ℝ) + 1) / ((splitBlockSize q d : ℝ) - 1) := by
      exact div_pos (by linarith) (by linarith)
    have hch_pos : 0 < ((2 * d).choose (2 * splitBlockSize q d) : ℝ) := by
      exact_mod_cast Nat.choose_pos (by omega : 2 * splitBlockSize q d ≤ 2 * d)
    have hlog_rec := Real.log_le_log hBd_pos hrec
    rw [Real.log_mul (mul_pos hBm_pos (Real.rpow_pos_of_pos hbase_pos _)).ne' hch_pos.ne',
      Real.log_mul hBm_pos.ne' (Real.rpow_pos_of_pos hbase_pos _).ne',
      Real.log_rpow hbase_pos] at hlog_rec
    have hsplit_s : splitScale q d =
        Real.sqrt (2 * pottsExp q) * Real.sqrt ((d : ℝ) / Real.log (d : ℝ)) := by
      rw [splitScale_def, show 2 * pottsExp q * (d : ℝ) / Real.log (d : ℝ) =
        (2 * pottsExp q) * ((d : ℝ) / Real.log (d : ℝ)) by ring, Real.sqrt_mul (by positivity)]
    have hcr_bound : Real.log (bhInt (splitBlockSize q d) q) ≤
        max C_cr 0 * Real.sqrt (2 * pottsExp q) * Real.sqrt ((d : ℝ) / Real.log (d : ℝ)) := by
      rw [Real.norm_of_nonneg (Real.log_nonneg hBm_ge1), Real.norm_of_nonneg hm_pos.le] at hcr
      calc Real.log (bhInt (splitBlockSize q d) q) ≤ C_cr * (splitBlockSize q d : ℝ) := hcr
        _ ≤ max C_cr 0 * (splitBlockSize q d : ℝ) :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) hm_pos.le
        _ ≤ max C_cr 0 * splitScale q d :=
            mul_le_mul_of_nonneg_left hmle (le_max_right _ _)
        _ = max C_cr 0 * Real.sqrt (2 * pottsExp q) * Real.sqrt ((d : ℝ) / Real.log (d : ℝ)) := by
            rw [hsplit_s]; ring
    have hlog_le_sqrt : Real.log (d : ℝ) ≤ Real.sqrt ((d : ℝ) / Real.log (d : ℝ)) := by
      have hsq : Real.log (d : ℝ) ^ 2 ≤ (d : ℝ) / Real.log (d : ℝ) := by
        rw [le_div_iff₀ hlog_pos]
        simpa [pow_succ] using hlog3
      calc Real.log (d : ℝ) = Real.sqrt (Real.log (d : ℝ) ^ 2) := (Real.sqrt_sq hlog_pos.le).symm
        _ ≤ Real.sqrt ((d : ℝ) / Real.log (d : ℝ)) := Real.sqrt_le_sqrt hsq
    have hHC' :
        pottsExp q * ((d : ℝ) - (splitBlockSize q d : ℝ)) *
            Real.log (((splitBlockSize q d : ℝ) + 1) / ((splitBlockSize q d : ℝ) - 1)) ≤
          Real.sqrt (2 * pottsExp q) * Real.sqrt ((d : ℝ) * Real.log (d : ℝ)) +
            C_HC * Real.sqrt ((d : ℝ) / Real.log (d : ℝ)) := by
      have h1 : C_HC * Real.log (d : ℝ) ≤ C_HC * Real.sqrt ((d : ℝ) / Real.log (d : ℝ)) :=
        mul_le_mul_of_nonneg_left hlog_le_sqrt hCHC_pos.le
      linarith
    have hbin' :
        Real.log (((2 * d).choose (2 * splitBlockSize q d) : ℝ)) ≤
          Real.sqrt (2 * pottsExp q) * Real.sqrt ((d : ℝ) * Real.log (d : ℝ)) +
            Real.sqrt (2 * pottsExp q) * Real.sqrt ((d : ℝ) / Real.log (d : ℝ)) *
              Real.log (Real.log (d : ℝ)) +
            max C_bin 0 * Real.sqrt ((d : ℝ) / Real.log (d : ℝ)) := by
      rw [Real.norm_eq_abs, Real.norm_of_nonneg (Real.sqrt_nonneg _)] at hbin
      have h1 := (le_abs_self _).trans hbin
      have h2 : C_bin * Real.sqrt ((d : ℝ) / Real.log (d : ℝ)) ≤
          max C_bin 0 * Real.sqrt ((d : ℝ) / Real.log (d : ℝ)) :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.sqrt_nonneg _)
      linarith
    dsimp only [E]
    rw [hc_half, hc_eq]
    linarith
  let K : ℝ := max (max C_cr 0 * Real.sqrt (2 * pottsExp q) + C_HC + max C_bin 0) 0
  let E_pos : ℕ → ℝ := fun d ↦ max (E d) 0
  refine ⟨E_pos, ?_, ?_⟩
  · refine Asymptotics.IsBigO.of_bound K ?_
    filter_upwards [hE_upper, Filter.eventually_ge_atTop 2] with d hEd hd2
    have hlog_pos : 0 < Real.log (d : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < d))
    have hB_nn : 0 ≤ Real.sqrt ((d : ℝ) / Real.log (d : ℝ)) := Real.sqrt_nonneg _
    have hEd_K : E d ≤ K * Real.sqrt ((d : ℝ) / Real.log (d : ℝ)) :=
      hEd.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hB_nn)
    rw [Real.norm_of_nonneg (le_max_right _ _), Real.norm_of_nonneg hB_nn]
    exact max_le hEd_K (mul_nonneg (le_max_right _ _) hB_nn)
  · filter_upwards [Filter.eventually_ge_atTop 1] with d hd1
    have hBd_ge1 : 1 ≤ bhInt d q := by
      rw [bhInt_def]
      exact le_csSup (bddAbove_bhIntRatios hq hd1) (one_mem_bhIntRatios hd1)
    have hBd_pos : 0 < bhInt d q := lt_of_lt_of_le zero_lt_one hBd_ge1
    have hle : Real.log (bhInt d q) ≤
        subexpConst q * Real.sqrt ((d : ℝ) * Real.log (d : ℝ)) +
          (subexpConst q / 2) * Real.sqrt ((d : ℝ) / Real.log (d : ℝ)) *
            Real.log (Real.log (d : ℝ)) + E_pos d := by
      have h1 : E d ≤ E_pos d := le_max_left _ _
      dsimp only [E] at h1
      linarith
    calc bhInt d q = Real.exp (Real.log (bhInt d q)) := (Real.exp_log hBd_pos).symm
      _ ≤ Real.exp _ := Real.exp_le_exp.mpr hle

/-- **Second-order refinement** (`\label{rem:second-order-refinement}`):
for every fixed `q ≥ 2`, there exists `E = O_q(√(d / log d))` such that eventually as `d → ∞`,
`BH^{int}_{d,q} ≤ exp (c_q √(d log d) + (c_q / 2) √(d / log d) log log d + E d)`. -/
theorem second_order_refinement {q : ℕ} [NeZero q] (hq : 2 ≤ q) :
    ∃ E : ℕ → ℝ,
      (E =O[atTop] (fun d : ℕ ↦ Real.sqrt ((d : ℝ) / Real.log (d : ℝ)))) ∧
      (∀ᶠ d : ℕ in atTop,
        bhInt d q ≤
          Real.exp (subexpConst q * Real.sqrt ((d : ℝ) * Real.log (d : ℝ)) +
            (subexpConst q / 2) * Real.sqrt ((d : ℝ) / Real.log (d : ℝ)) *
              Real.log (Real.log (d : ℝ)) + E d)) :=
  bh_int_refined_upper hq

/-- **Subexponential interaction-order Bohnenblust--Hille inequality (Theorem A)**
(`\label{thm:main}`, `\label{eq:main-theorem-intro}`): for every fixed `q ≥ 2`, there exists
`E = O_q(√(d / log d) log log d)` such that eventually as `d → ∞`,
`BH^{int}_{d,q} ≤ exp (c_q √(d log d) + E d)`. -/
theorem subexponential_bh_int {q : ℕ} [NeZero q] (hq : 2 ≤ q) :
    ∃ E : ℕ → ℝ,
      (E =O[atTop] (fun d : ℕ ↦
        Real.sqrt ((d : ℝ) / Real.log (d : ℝ)) * Real.log (Real.log (d : ℝ)))) ∧
      (∀ᶠ d : ℕ in atTop,
        bhInt d q ≤
          Real.exp (subexpConst q * Real.sqrt ((d : ℝ) * Real.log (d : ℝ)) + E d)) := by
  obtain ⟨E₁, hE₁_O, hE₁_le⟩ := bh_int_refined_upper hq
  let E : ℕ → ℝ := fun d ↦
    (subexpConst q / 2) * Real.sqrt ((d : ℝ) / Real.log (d : ℝ)) *
      Real.log (Real.log (d : ℝ)) + E₁ d
  have hloglog_top : Tendsto (fun d : ℕ ↦ Real.log (Real.log (d : ℝ))) atTop atTop :=
    Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have hE₁_scaled : E₁ =O[atTop]
      (fun d : ℕ ↦ Real.sqrt ((d : ℝ) / Real.log (d : ℝ)) * Real.log (Real.log (d : ℝ))) := by
    obtain ⟨C₁, hC₁⟩ := hE₁_O.bound
    refine Asymptotics.IsBigO.of_bound (max C₁ 0) ?_
    filter_upwards [hC₁, hloglog_top.eventually (Filter.eventually_ge_atTop (1 : ℝ)),
      Filter.eventually_ge_atTop 3] with d hd hll hd3
    have hlog_pos : 0 < Real.log (d : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < d))
    rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)] at hd
    rw [Real.norm_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) (by linarith))]
    calc ‖E₁ d‖ ≤ C₁ * Real.sqrt ((d : ℝ) / Real.log (d : ℝ)) := hd
      _ ≤ max C₁ 0 * Real.sqrt ((d : ℝ) / Real.log (d : ℝ)) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.sqrt_nonneg _)
      _ ≤ max C₁ 0 * (Real.sqrt ((d : ℝ) / Real.log (d : ℝ)) * Real.log (Real.log (d : ℝ))) :=
          mul_le_mul_of_nonneg_left (le_mul_of_one_le_right (Real.sqrt_nonneg _) hll)
            (le_max_right _ _)
  have hmain_term :
      (fun d : ℕ ↦ (subexpConst q / 2) * Real.sqrt ((d : ℝ) / Real.log (d : ℝ)) *
        Real.log (Real.log (d : ℝ))) =O[atTop]
      (fun d : ℕ ↦ Real.sqrt ((d : ℝ) / Real.log (d : ℝ)) * Real.log (Real.log (d : ℝ))) := by
    have hhc_nn : 0 ≤ subexpConst q / 2 := by
      have : 0 < pottsExp q := pottsExp_pos hq
      rw [subexpConst_def q]; positivity
    refine Asymptotics.IsBigO.of_bound (subexpConst q / 2) ?_
    filter_upwards with d
    rw [Real.norm_eq_abs, Real.norm_eq_abs, mul_assoc, abs_mul, abs_of_nonneg hhc_nn]
  refine ⟨E, hmain_term.add hE₁_scaled, ?_⟩
  filter_upwards [hE₁_le] with d hd
  refine hd.trans_eq ?_
  dsimp only [E]
  ring_nf

/-- **Total-degree consequence (Corollary A.1)** (`\label{cor:total-degree}`,
`\label{eq:total-degree-consequence-intro}`): for every fixed `q ≥ 2`, there exists
`E = O_q(√(d / log d) log log d)` such that eventually as `d → ∞`,
`BH^{deg}_{d,q} ≤ exp (c_q √(d log d) + E d)`, and in particular
`log BH^{deg}_{d,q} / d → 0` (`BH^{deg}_{d,q} = exp(o(d))`). -/
theorem subexponential_bh_deg {q : ℕ} [NeZero q] (hq : 2 ≤ q) :
    (∃ E : ℕ → ℝ,
      (E =O[atTop] (fun d : ℕ ↦
        Real.sqrt ((d : ℝ) / Real.log (d : ℝ)) * Real.log (Real.log (d : ℝ)))) ∧
      (∀ᶠ d : ℕ in atTop,
        bhDeg d q ≤
          Real.exp (subexpConst q * Real.sqrt ((d : ℝ) * Real.log (d : ℝ)) + E d))) ∧
    Tendsto (fun d : ℕ ↦ Real.log (bhDeg d q) / (d : ℝ)) atTop (𝓝 0) := by
  obtain ⟨E, hE_O, hE_le⟩ := subexponential_bh_int hq
  have hdeg_le : ∀ᶠ d : ℕ in atTop,
      bhDeg d q ≤ Real.exp (subexpConst q * Real.sqrt ((d : ℝ) * Real.log (d : ℝ)) + E d) := by
    filter_upwards [hE_le, Filter.eventually_ge_atTop 1] with d hd hd1
    exact (bhDeg_le_bhInt_of_bddAbove hd1 (bddAbove_bhIntRatios hq hd1)).trans hd
  refine ⟨⟨E, hE_O, hdeg_le⟩, ?_⟩
  have hc_eq : subexpConst q = 2 * Real.sqrt (2 * pottsExp q) := subexpConst_def q
  have hc_nn : 0 ≤ subexpConst q := by
    have : 0 < pottsExp q := pottsExp_pos hq
    rw [hc_eq]; positivity
  obtain ⟨C, hC⟩ := hE_O.bound
  have hlogd_div_d : Tendsto (fun d : ℕ ↦ Real.log (d : ℝ) / (d : ℝ)) atTop (𝓝 0) := by
    have h := (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp
      tendsto_natCast_atTop_atTop
    simpa only [Function.comp_def, pow_one, one_mul, add_zero] using h
  have hsqrt_div : Tendsto (fun d : ℕ ↦ Real.sqrt (Real.log (d : ℝ) / (d : ℝ))) atTop (𝓝 0) := by
    have h1 := (Real.continuous_sqrt.tendsto 0).comp hlogd_div_d
    simpa [Function.comp_def] using h1
  have hE_div_d : Tendsto (fun d : ℕ ↦ |C| * (Real.sqrt ((d : ℝ) / Real.log (d : ℝ)) *
      Real.log (Real.log (d : ℝ))) / (d : ℝ)) atTop (𝓝 0) := by
    have hloglog_le : ∀ᶠ d : ℕ in atTop, Real.log (Real.log (d : ℝ)) ≤ Real.log (d : ℝ) := by
      filter_upwards [Filter.eventually_ge_atTop 3] with d hd3
      have hlog_pos : 0 < Real.log (d : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < d))
      linarith [Real.log_le_sub_one_of_pos hlog_pos]
    have hsqrt_inv : Tendsto (fun d : ℕ ↦ |C| * Real.sqrt (Real.log (d : ℝ) / (d : ℝ)))
        atTop (𝓝 0) := by
      simpa using hsqrt_div.const_mul |C|
    refine squeeze_zero' ?_ ?_ hsqrt_inv
    · filter_upwards [Filter.eventually_ge_atTop 10] with d hd10
      have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
      have hlog_pos : 0 < Real.log (d : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < d))
      have hloglog_nn : 0 ≤ Real.log (Real.log (d : ℝ)) := by
        have h1 : 1 < Real.log (d : ℝ) := by
          have hexp : Real.exp 1 < (d : ℝ) := by
            have hd_real : (10 : ℝ) ≤ (d : ℝ) := Nat.ofNat_le_cast.mpr hd10
            linarith [Real.exp_one_lt_d9, hd_real]
          rw [← Real.log_exp 1]
          exact Real.log_lt_log (Real.exp_pos 1) hexp
        exact (Real.log_pos h1).le
      positivity
    · filter_upwards [hloglog_le, Filter.eventually_ge_atTop 10] with d hll hd10
      have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
      have hlog_pos : 0 < Real.log (d : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < d))
      have hlog_sqrt : Real.sqrt ((d : ℝ) / Real.log (d : ℝ)) * Real.log (d : ℝ) / (d : ℝ) =
          Real.sqrt (Real.log (d : ℝ) / (d : ℝ)) := by
        have hsq : (Real.sqrt ((d : ℝ) / Real.log (d : ℝ)) * Real.log (d : ℝ) / (d : ℝ)) ^ 2 =
            (Real.sqrt (Real.log (d : ℝ) / (d : ℝ))) ^ 2 := by
          rw [div_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
          field_simp [hd_pos.ne', hlog_pos.ne']
        exact (sq_eq_sq₀ (by positivity) (by positivity)).mp hsq
      calc |C| * (Real.sqrt ((d : ℝ) / Real.log (d : ℝ)) * Real.log (Real.log (d : ℝ))) / (d : ℝ)
          ≤ |C| * (Real.sqrt ((d : ℝ) / Real.log (d : ℝ)) * Real.log (d : ℝ)) / (d : ℝ) := by
            gcongr
        _ = |C| * (Real.sqrt ((d : ℝ) / Real.log (d : ℝ)) * Real.log (d : ℝ) / (d : ℝ)) := by ring
        _ = |C| * Real.sqrt (Real.log (d : ℝ) / (d : ℝ)) := by rw [hlog_sqrt]
  have hcomb_lim : Tendsto (fun d : ℕ ↦
      subexpConst q * Real.sqrt (Real.log (d : ℝ) / (d : ℝ)) +
        |C| * (Real.sqrt ((d : ℝ) / Real.log (d : ℝ)) * Real.log (Real.log (d : ℝ))) / (d : ℝ))
      atTop (𝓝 0) := by
    simpa using (hsqrt_div.const_mul (subexpConst q)).add hE_div_d
  refine squeeze_zero' ?_ ?_ hcomb_lim
  · filter_upwards [Filter.eventually_ge_atTop 1] with d hd1
    have h1 : 1 ≤ bhDeg d q := by
      rw [bhDeg_def]
      exact le_csSup (bddAbove_bhDegRatios hq hd1) (one_mem_bhDegRatios hd1)
    exact div_nonneg (Real.log_nonneg h1) (Nat.cast_nonneg _)
  · filter_upwards [hdeg_le, hC, Filter.eventually_ge_atTop 10] with d hd_deg hEd hd10
    have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
    have hlog_pos : 0 < Real.log (d : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < d))
    have h1 : 1 ≤ bhDeg d q := by
      rw [bhDeg_def]
      exact le_csSup (bddAbove_bhDegRatios hq (by omega)) (one_mem_bhDegRatios (by omega))
    have hlog_le :=
      (Real.log_le_log (lt_of_lt_of_le zero_lt_one h1) hd_deg).trans_eq (Real.log_exp _)
    have hloglog_nn : 0 ≤ Real.log (Real.log (d : ℝ)) := by
      have hgt : 1 < Real.log (d : ℝ) := by
        have hexp : Real.exp 1 < (d : ℝ) := by
          have hd_real : (10 : ℝ) ≤ (d : ℝ) := Nat.ofNat_le_cast.mpr hd10
          linarith [Real.exp_one_lt_d9, hd_real]
        rw [← Real.log_exp 1]
        exact Real.log_lt_log (Real.exp_pos 1) hexp
      exact (Real.log_pos hgt).le
    rw [Real.norm_eq_abs, Real.norm_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) hloglog_nn)] at hEd
    have hEd_le : E d ≤ |C| * (Real.sqrt ((d : ℝ) / Real.log (d : ℝ)) *
        Real.log (Real.log (d : ℝ))) :=
      (le_abs_self _).trans (hEd.trans (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)))
    have hsqrt_div_eq : Real.sqrt ((d : ℝ) * Real.log (d : ℝ)) / (d : ℝ) =
        Real.sqrt (Real.log (d : ℝ) / (d : ℝ)) := by
      have hsq : (Real.sqrt ((d : ℝ) * Real.log (d : ℝ)) / (d : ℝ)) ^ 2 =
          (Real.sqrt (Real.log (d : ℝ) / (d : ℝ))) ^ 2 := by
        rw [div_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
        field_simp [hd_pos.ne']
      exact (sq_eq_sq₀ (by positivity) (by positivity)).mp hsq
    calc Real.log (bhDeg d q) / (d : ℝ)
        ≤ (subexpConst q * Real.sqrt ((d : ℝ) * Real.log (d : ℝ)) + E d) / (d : ℝ) :=
          div_le_div_of_nonneg_right hlog_le hd_pos.le
      _ ≤ (subexpConst q * Real.sqrt ((d : ℝ) * Real.log (d : ℝ)) +
            |C| * (Real.sqrt ((d : ℝ) / Real.log (d : ℝ)) * Real.log (Real.log (d : ℝ)))) /
            (d : ℝ) :=
          div_le_div_of_nonneg_right (add_le_add_right hEd_le _) hd_pos.le
      _ = subexpConst q * Real.sqrt (Real.log (d : ℝ) / (d : ℝ)) +
            |C| * (Real.sqrt ((d : ℝ) / Real.log (d : ℝ)) * Real.log (Real.log (d : ℝ))) /
              (d : ℝ) := by
          rw [add_div, mul_div_assoc, hsqrt_div_eq]

/-! ### Unconditional Bohr-radius corollaries (`sec:bohr`) -/

private lemma bhInt_subexp_tendsto_zero {q : ℕ} [NeZero q] (hq : 2 ≤ q) :
    Tendsto (fun d : ℕ ↦ Real.log (bhInt d q) / (d : ℝ)) atTop (𝓝 0) := by
  obtain ⟨E, hE_O, hE_le⟩ := subexponential_bh_int hq
  obtain ⟨C, hC⟩ := hE_O.bound
  have hlogd_div_d : Tendsto (fun d : ℕ ↦ Real.log (d : ℝ) / (d : ℝ)) atTop (𝓝 0) := by
    have h := (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp
      tendsto_natCast_atTop_atTop
    simpa only [Function.comp_def, pow_one, one_mul, add_zero] using h
  have hsqrt_div : Tendsto (fun d : ℕ ↦ Real.sqrt (Real.log (d : ℝ) / (d : ℝ))) atTop (𝓝 0) := by
    have h1 := (Real.continuous_sqrt.tendsto 0).comp hlogd_div_d
    simpa [Function.comp_def] using h1
  have hE_div_d : Tendsto (fun d : ℕ ↦ |C| * (Real.sqrt ((d : ℝ) / Real.log (d : ℝ)) *
      Real.log (Real.log (d : ℝ))) / (d : ℝ)) atTop (𝓝 0) := by
    have hloglog_le : ∀ᶠ d : ℕ in atTop, Real.log (Real.log (d : ℝ)) ≤ Real.log (d : ℝ) := by
      filter_upwards [Filter.eventually_ge_atTop 3] with d hd3
      have hlog_pos : 0 < Real.log (d : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < d))
      linarith [Real.log_le_sub_one_of_pos hlog_pos]
    have hsqrt_inv : Tendsto (fun d : ℕ ↦ |C| * Real.sqrt (Real.log (d : ℝ) / (d : ℝ)))
        atTop (𝓝 0) := by
      simpa using hsqrt_div.const_mul |C|
    refine squeeze_zero' ?_ ?_ hsqrt_inv
    · filter_upwards [Filter.eventually_ge_atTop 10] with d hd10
      have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
      have hlog_pos : 0 < Real.log (d : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < d))
      have hloglog_nn : 0 ≤ Real.log (Real.log (d : ℝ)) := by
        have h1 : 1 < Real.log (d : ℝ) := by
          have hexp : Real.exp 1 < (d : ℝ) := by
            have hd_real : (10 : ℝ) ≤ (d : ℝ) := Nat.ofNat_le_cast.mpr hd10
            linarith [Real.exp_one_lt_d9, hd_real]
          rw [← Real.log_exp 1]
          exact Real.log_lt_log (Real.exp_pos 1) hexp
        exact (Real.log_pos h1).le
      positivity
    · filter_upwards [hloglog_le, Filter.eventually_ge_atTop 10] with d hll hd10
      have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
      have hlog_pos : 0 < Real.log (d : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < d))
      have hlog_sqrt : Real.sqrt ((d : ℝ) / Real.log (d : ℝ)) * Real.log (d : ℝ) / (d : ℝ) =
          Real.sqrt (Real.log (d : ℝ) / (d : ℝ)) := by
        have hsq : (Real.sqrt ((d : ℝ) / Real.log (d : ℝ)) * Real.log (d : ℝ) / (d : ℝ)) ^ 2 =
            (Real.sqrt (Real.log (d : ℝ) / (d : ℝ))) ^ 2 := by
          rw [div_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
          field_simp [hd_pos.ne', hlog_pos.ne']
        exact (sq_eq_sq₀ (by positivity) (by positivity)).mp hsq
      calc |C| * (Real.sqrt ((d : ℝ) / Real.log (d : ℝ)) * Real.log (Real.log (d : ℝ))) / (d : ℝ)
          ≤ |C| * (Real.sqrt ((d : ℝ) / Real.log (d : ℝ)) * Real.log (d : ℝ)) / (d : ℝ) := by
            gcongr
        _ = |C| * (Real.sqrt ((d : ℝ) / Real.log (d : ℝ)) * Real.log (d : ℝ) / (d : ℝ)) := by ring
        _ = |C| * Real.sqrt (Real.log (d : ℝ) / (d : ℝ)) := by rw [hlog_sqrt]
  have hcomb_lim : Tendsto (fun d : ℕ ↦
      subexpConst q * Real.sqrt (Real.log (d : ℝ) / (d : ℝ)) +
        |C| * (Real.sqrt ((d : ℝ) / Real.log (d : ℝ)) * Real.log (Real.log (d : ℝ))) / (d : ℝ))
      atTop (𝓝 0) := by
    simpa using (hsqrt_div.const_mul (subexpConst q)).add hE_div_d
  refine squeeze_zero' ?_ ?_ hcomb_lim
  · filter_upwards [Filter.eventually_ge_atTop 1] with d hd1
    have h1 : 1 ≤ bhInt d q := by
      rw [bhInt_def]
      exact le_csSup (bddAbove_bhIntRatios hq hd1) (one_mem_bhIntRatios hd1)
    exact div_nonneg (Real.log_nonneg h1) (Nat.cast_nonneg _)
  · filter_upwards [hE_le, hC, Filter.eventually_ge_atTop 10] with d hd_int hEd hd10
    have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
    have hlog_pos : 0 < Real.log (d : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < d))
    have h1 : 1 ≤ bhInt d q := by
      rw [bhInt_def]
      exact le_csSup (bddAbove_bhIntRatios hq (by omega)) (one_mem_bhIntRatios (by omega))
    have hlog_le :=
      (Real.log_le_log (lt_of_lt_of_le zero_lt_one h1) hd_int).trans_eq (Real.log_exp _)
    have hloglog_nn : 0 ≤ Real.log (Real.log (d : ℝ)) := by
      have hgt : 1 < Real.log (d : ℝ) := by
        have hexp : Real.exp 1 < (d : ℝ) := by
          have hd_real : (10 : ℝ) ≤ (d : ℝ) := Nat.ofNat_le_cast.mpr hd10
          linarith [Real.exp_one_lt_d9, hd_real]
        rw [← Real.log_exp 1]
        exact Real.log_lt_log (Real.exp_pos 1) hexp
      exact (Real.log_pos hgt).le
    rw [Real.norm_eq_abs, Real.norm_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) hloglog_nn)] at hEd
    have hEd_le : E d ≤ |C| * (Real.sqrt ((d : ℝ) / Real.log (d : ℝ)) *
        Real.log (Real.log (d : ℝ))) :=
      (le_abs_self _).trans (hEd.trans (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)))
    have hsqrt_div_eq : Real.sqrt ((d : ℝ) * Real.log (d : ℝ)) / (d : ℝ) =
        Real.sqrt (Real.log (d : ℝ) / (d : ℝ)) := by
      have hsq : (Real.sqrt ((d : ℝ) * Real.log (d : ℝ)) / (d : ℝ)) ^ 2 =
          (Real.sqrt (Real.log (d : ℝ) / (d : ℝ))) ^ 2 := by
        rw [div_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
        field_simp [hd_pos.ne']
      exact (sq_eq_sq₀ (by positivity) (by positivity)).mp hsq
    calc Real.log (bhInt d q) / (d : ℝ)
        ≤ (subexpConst q * Real.sqrt ((d : ℝ) * Real.log (d : ℝ)) + E d) / (d : ℝ) :=
          div_le_div_of_nonneg_right hlog_le hd_pos.le
      _ ≤ (subexpConst q * Real.sqrt ((d : ℝ) * Real.log (d : ℝ)) +
            |C| * (Real.sqrt ((d : ℝ) / Real.log (d : ℝ)) * Real.log (Real.log (d : ℝ)))) /
            (d : ℝ) :=
          div_le_div_of_nonneg_right (add_le_add_right hEd_le _) hd_pos.le
      _ = subexpConst q * Real.sqrt (Real.log (d : ℝ) / (d : ℝ)) +
            |C| * (Real.sqrt ((d : ℝ) / Real.log (d : ℝ)) * Real.log (Real.log (d : ℝ))) /
              (d : ℝ) := by
          rw [add_div, mul_div_assoc, hsqrt_div_eq]

private lemma bohr_uncond_hypotheses {q : ℕ} [NeZero q] (hq : 2 ≤ q)
    {d : ℕ → ℕ} (hd_top : Tendsto d atTop atTop) :
    (∀ᶠ N in atTop, BddAbove (bhIntRatios (d N) q)) ∧
    Tendsto (fun N ↦ Real.log (bhInt (d N) q) / (d N : ℝ)) atTop (𝓝 0) := by
  refine ⟨?_, (bhInt_subexp_tendsto_zero hq).comp hd_top⟩
  filter_upwards [hd_top.eventually (Filter.eventually_ge_atTop 1)] with N hd1
  exact bddAbove_bhIntRatios hq hd1

/-- Unconditional two-sided bounds on the interaction Bohr radius `R_{N,q}^{(d)}`
(`\label{thm:bohr-radius}`, `\label{eq:bohr-two-sided}`). -/
theorem interaction_bohr_radius_bounds_uncond {N q d : ℕ} [NeZero q] (hq : 2 ≤ q)
    (hd1 : 1 ≤ d) (hdN : d ≤ N) :
    (bhInt d q) ^ (-(1 : ℝ) / (d : ℝ)) *
        ((N.choose d : ℝ) ^ (-((d : ℝ) - 1) / (2 * (d : ℝ) ^ 2))) *
        ((q : ℝ) - 1) ^ (-((d : ℝ) - 1) / (2 * (d : ℝ))) ≤
      layerBohrRadius N q d ∧
    layerBohrRadius N q d ≤
      (2 * Real.sqrt ((N : ℝ) * Real.log q + Real.log 8)) ^ ((1 : ℝ) / (d : ℝ)) *
        ((N.choose d : ℝ) ^ (-(1 : ℝ) / (2 * (d : ℝ)))) *
        ((q : ℝ) - 1) ^ (-(1 : ℝ) / 2) :=
  interaction_bohr_radius_bounds hq hd1 hdN (bddAbove_bhIntRatios hq hd1)

/-- Unconditional asymptotic formula for the interaction Bohr radius
(`\label{thm:bohr-radius}`, `\label{eq:bohr-general-asymptotic}`). -/
theorem interaction_bohr_radius_asymptotic_uncond {q : ℕ} [NeZero q] (hq : 2 ≤ q)
    {d : ℕ → ℕ} (hd_top : Tendsto d atTop atTop)
    (hd_oN : Tendsto (fun N ↦ (d N : ℝ) / (N : ℝ)) atTop (𝓝 0)) :
    Tendsto
      (fun N ↦ layerBohrRadius N q (d N) /
        ((N : ℝ) ^ ((1 : ℝ) / (2 * (d N : ℝ))) *
          Real.sqrt ((d N : ℝ) / (Real.exp 1 * ((q : ℝ) - 1) * (N : ℝ)))))
      atTop (𝓝 1) :=
  let h := bohr_uncond_hypotheses hq hd_top
  interaction_bohr_radius_asymptotic hq hd_top hd_oN h.1 h.2

/-- Unconditional contrasting Bohr regimes (`\label{cor:bohr-complementary-regimes}`). -/
theorem bohr_complementary_regimes_uncond {q : ℕ} [NeZero q] (hq : 2 ≤ q)
    {d : ℕ → ℕ} (hd_top : Tendsto d atTop atTop)
    (hd_oN : Tendsto (fun N ↦ (d N : ℝ) / (N : ℝ)) atTop (𝓝 0)) :
    (Tendsto (fun N : ℕ ↦ Real.log (N : ℝ) / (d N : ℝ)) atTop (𝓝 0) →
      Tendsto
        (fun N : ℕ ↦ layerBohrRadius N q (d N) /
          Real.sqrt ((d N : ℝ) / (Real.exp 1 * ((q : ℝ) - 1) * (N : ℝ))))
        atTop (𝓝 1)) ∧
    (∀ {τ : ℝ}, 0 < τ →
      Tendsto (fun N : ℕ ↦ (d N : ℝ) / Real.log (N : ℝ)) atTop (𝓝 τ) →
      Tendsto
        (fun N : ℕ ↦ layerBohrRadius N q (d N) /
          (Real.exp (1 / (2 * τ)) *
            Real.sqrt ((d N : ℝ) / (Real.exp 1 * ((q : ℝ) - 1) * (N : ℝ)))))
        atTop (𝓝 1)) :=
  let h := bohr_uncond_hypotheses hq hd_top
  bohr_complementary_regimes hq hd_top hd_oN h.1 h.2

/-- Unconditional critical logarithmic scale for the Bohr radius
(`\label{eq:bohr-critical-scale}`). -/
theorem bohr_critical_scale_uncond {q : ℕ} [NeZero q] (hq : 2 ≤ q)
    {d : ℕ → ℕ} (hd_top : Tendsto d atTop atTop)
    (hd_oN : Tendsto (fun N ↦ (d N : ℝ) / (N : ℝ)) atTop (𝓝 0))
    (hcrit : Tendsto (fun N ↦ (d N : ℝ) / Real.log (N : ℝ)) atTop (𝓝 1)) :
    Tendsto
      (fun N ↦ layerBohrRadius N q (d N) /
        Real.sqrt (Real.log (N : ℝ) / (((q : ℝ) - 1) * (N : ℝ))))
      atTop (𝓝 1) :=
  let h := bohr_uncond_hypotheses hq hd_top
  bohr_critical_scale hq hd_top hd_oN h.1 h.2 hcrit

end

end

end Papers.arxiv_2608_05366
