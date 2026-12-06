module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Brian Diaz, Pascal Normanyo, "Dirichlet
   Series and Asymptotics for Generalized Legendre Factorials", arXiv:2603.13720 (v2),
   https://arxiv.org/abs/2603.13720v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.NumberTheory.NumberField.Basic
public import Papers.arxiv_2603_13720.LaurentResidue
public import Papers.arxiv_2603_13720.PerronInterval
public import PaperLib.NumberTheory.LSeries.EffectivePerron

import Mathlib.Analysis.Complex.ExponentialBounds
import TauCeti.NumberTheory.ArithmeticDirichletSeries.Perron.Basic
import TauCeti.NumberTheory.ArithmeticDirichletSeries.Perron.Formula

/-!
# Truncated Perron Formula for Generalized Legendre Factorials

This module formalizes the truncated Perron formula machinery supporting the alternative
contour-shift proof of Theorem 1.1 (`thm:main`) of Diaz–Normanyo, *Dirichlet Series and
Stirling-Type Asymptotics for Generalized Legendre Factorials* (`arXiv:2603.13720v2`), using
standard Lean axioms.

## Main declarations

* `norm_truncatedPerronKernel_sub_mul_one_le`, `norm_truncatedPerronKernel_sub_step_min_le`, and
  `norm_perronIntegral_sub_sum_min_le`: uniform finite-height Perron kernel and truncated Perron
  error bounds using the `min 1 (1 / (T * |log (x / n)|))` smoothing on `[x / 2, 2 * x]` and the
  `L¹` tail outside `[x / 2, 2 * x]`.
* `perronIntegral_incrementB_eq_contour`: identification of `PaperLib.LSeries.perronIntegral` of
  `incrementB` with the vertical contour integral of `dirichletSeriesDCont K S f c (u) * x^u / u`
  along `Re(u) = b > 1`.
* `prop_perron_halfInt_general`, `prop_perron_halfInt`, and `prop_perron_halfInt_contour`:
  truncated Perron's formula at half-integer cutoffs `x = N + 1 / 2` and contour form on
  `Re(s) = 1 + 1 / log x`.
-/

public section

namespace Papers.arxiv_2603_13720

open Complex Filter MeasureTheory
open scoped NumberField Real

/-! ### Uniform Perron kernel bounds -/

/-- Near `y = 1`, the truncated Perron kernel differs from `y ^ c * K(1, c, T)` by at most
`y ^ c * (T * |log y| / π)`. -/
theorem norm_truncatedPerronKernel_sub_mul_one_le {y c T : ℝ}
    (hy : 0 < y) (hc : 0 < c) (hT : 0 ≤ T) :
    ‖TauCeti.truncatedPerronKernel y c T -
        ((y ^ c : ℝ) : ℂ) * TauCeti.truncatedPerronKernel 1 c T‖ ≤
      y ^ c * (T * |Real.log y| / Real.pi) := by
  have hint_y : IntervalIntegrable (TauCeti.perronIntegrand y c) volume (-T) T :=
    TauCeti.intervalIntegrable_perronIntegrand hy.ne' hc.ne' (-T) T
  have hint_1 : IntervalIntegrable (TauCeti.perronIntegrand 1 c) volume (-T) T :=
    TauCeti.intervalIntegrable_perronIntegrand one_ne_zero hc.ne' (-T) T
  have hint_mul :
      IntervalIntegrable (fun t : ℝ ↦ ((y ^ c : ℝ) : ℂ) * TauCeti.perronIntegrand 1 c t)
        volume (-T) T :=
    hint_1.const_mul ((y ^ c : ℝ) : ℂ)
  have hdiff_eq : TauCeti.truncatedPerronKernel y c T -
      ((y ^ c : ℝ) : ℂ) * TauCeti.truncatedPerronKernel 1 c T =
      ((2 * Real.pi : ℝ) : ℂ)⁻¹ * ∫ t in -T..T,
        (TauCeti.perronIntegrand y c t -
          ((y ^ c : ℝ) : ℂ) * TauCeti.perronIntegrand 1 c t) := by
    rw [TauCeti.truncatedPerronKernel_def, TauCeti.truncatedPerronKernel_def,
      mul_left_comm ((y ^ c : ℝ) : ℂ), ← mul_sub,
      ← intervalIntegral.integral_const_mul ((y ^ c : ℝ) : ℂ) (TauCeti.perronIntegrand 1 c),
      ← intervalIntegral.integral_sub hint_y hint_mul]
  have hyc : (y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hy.ne'
  have hintegrand_eq : ∀ t : ℝ,
      TauCeti.perronIntegrand y c t -
          ((y ^ c : ℝ) : ℂ) * TauCeti.perronIntegrand 1 c t =
        ((y ^ c : ℝ) : ℂ) * (Complex.exp (Complex.I * ((t * Real.log y : ℝ) : ℂ)) - 1) /
          ((c : ℂ) + t * Complex.I) := by
    intro t
    rw [TauCeti.perronIntegrand_def, TauCeti.perronIntegrand_one,
      Complex.cpow_add (c : ℂ) ((t : ℂ) * Complex.I) hyc,
      ← Complex.ofReal_cpow hy.le c, Complex.cpow_def_of_ne_zero hyc,
      ← Complex.ofReal_log hy.le]
    have hexp : (Real.log y : ℂ) * ((t : ℂ) * Complex.I) =
        Complex.I * ((t * Real.log y : ℝ) : ℂ) := by
      push_cast
      ring
    rw [hexp]
    simp only [div_eq_mul_inv]
    ring
  have hbound : ∀ t ∈ Set.uIoc (-T) T,
      ‖TauCeti.perronIntegrand y c t -
          ((y ^ c : ℝ) : ℂ) * TauCeti.perronIntegrand 1 c t‖ ≤
        y ^ c * |Real.log y| := by
    intro t _
    rw [hintegrand_eq t, norm_div, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (Real.rpow_nonneg hy.le c)]
    have hexp_le : ‖Complex.exp (Complex.I * ((t * Real.log y : ℝ) : ℂ)) - 1‖ ≤
        |t * Real.log y| := by
      simpa [Real.norm_eq_abs] using
        (Real.norm_exp_I_mul_ofReal_sub_one_le (x := t * Real.log y))
    have him_le : |t| ≤ ‖(c : ℂ) + (t : ℂ) * Complex.I‖ := by
      simpa using Complex.abs_im_le_norm ((c : ℂ) + (t : ℂ) * Complex.I)
    have hct_ne : (c : ℂ) + (t : ℂ) * Complex.I ≠ 0 :=
      fun h ↦ hc.ne' (by simpa using congrArg Complex.re h)
    have hden_pos : 0 < ‖(c : ℂ) + (t : ℂ) * Complex.I‖ := norm_pos_iff.mpr hct_ne
    calc y ^ c * ‖Complex.exp (Complex.I * ((t * Real.log y : ℝ) : ℂ)) - 1‖ /
          ‖(c : ℂ) + (t : ℂ) * Complex.I‖
        ≤ y ^ c * (|t| * |Real.log y|) / ‖(c : ℂ) + (t : ℂ) * Complex.I‖ := by
          gcongr
          simpa [abs_mul] using hexp_le
      _ = y ^ c * |Real.log y| * (|t| / ‖(c : ℂ) + (t : ℂ) * Complex.I‖) := by ring
      _ ≤ y ^ c * |Real.log y| * 1 := by
          gcongr
          exact (div_le_one hden_pos).mpr him_le
      _ = y ^ c * |Real.log y| := mul_one _
  have hint_le := intervalIntegral.norm_integral_le_of_norm_le_const hbound
  have hlen : |T - -T| = 2 * T := by
    rw [sub_neg_eq_add, abs_of_nonneg (by linarith)]
    ring
  rw [hlen] at hint_le
  have hnorm_pi : ‖((2 * Real.pi : ℝ) : ℂ)⁻¹‖ = (2 * Real.pi)⁻¹ := by
    rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  rw [hdiff_eq, norm_mul, hnorm_pi]
  calc (2 * Real.pi)⁻¹ *
        ‖∫ t in -T..T,
          TauCeti.perronIntegrand y c t -
            ((y ^ c : ℝ) : ℂ) * TauCeti.perronIntegrand 1 c t‖
      ≤ (2 * Real.pi)⁻¹ * (y ^ c * |Real.log y| * (2 * T)) := by gcongr
    _ = y ^ c * (T * |Real.log y| / Real.pi) := by
        have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
        field_simp

/-- Uniform Perron kernel bound combining the near-`1` estimate and the far-from-`1` estimate. -/
theorem norm_truncatedPerronKernel_sub_step_min_le {y c T : ℝ}
    (hy : 0 < y) (hne : y ≠ 1) (hc : 0 < c) (hT : 0 < T) :
    ‖TauCeti.truncatedPerronKernel y c T - TauCeti.perronStep y‖ ≤
      (2 * y ^ c + 1) * min 1 (1 / (T * |Real.log y|)) := by
  have hlog : 0 < |Real.log y| := abs_pos.mpr (Real.log_ne_zero_of_pos_of_ne_one hy hne)
  have hTlog : 0 < T * |Real.log y| := mul_pos hT hlog
  have hyc_nn : 0 ≤ y ^ c := Real.rpow_nonneg hy.le c
  by_cases hsmall : T * |Real.log y| ≤ 1
  · have hmin : min 1 (1 / (T * |Real.log y|)) = 1 :=
      min_eq_left ((one_le_div hTlog).mpr hsmall)
    rw [hmin, mul_one]
    have h1 := norm_truncatedPerronKernel_sub_mul_one_le hy hc hT.le
    have h2 : ‖((y ^ c : ℝ) : ℂ) * TauCeti.truncatedPerronKernel 1 c T‖ ≤ y ^ c := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hyc_nn]
      simpa using mul_le_mul_of_nonneg_left
        (TauCeti.norm_truncatedPerronKernel_one_le hc.ne' T) hyc_nn
    have h3 : ‖TauCeti.perronStep y‖ ≤ 1 := TauCeti.norm_perronStep_le_one y
    have hpi1 : (1 : ℝ) ≤ Real.pi := by linarith [Real.pi_gt_three]
    have h4 : y ^ c * (T * |Real.log y| / Real.pi) ≤ y ^ c := by
      calc y ^ c * (T * |Real.log y| / Real.pi)
          ≤ y ^ c * (1 / 1) := by gcongr
        _ = y ^ c := by ring
    have htri : ‖TauCeti.truncatedPerronKernel y c T - TauCeti.perronStep y‖ ≤
        ‖TauCeti.truncatedPerronKernel y c T -
            ((y ^ c : ℝ) : ℂ) * TauCeti.truncatedPerronKernel 1 c T‖ +
          ‖((y ^ c : ℝ) : ℂ) * TauCeti.truncatedPerronKernel 1 c T‖ +
          ‖TauCeti.perronStep y‖ := by
      calc ‖TauCeti.truncatedPerronKernel y c T - TauCeti.perronStep y‖
          = ‖(TauCeti.truncatedPerronKernel y c T -
                ((y ^ c : ℝ) : ℂ) * TauCeti.truncatedPerronKernel 1 c T) +
              (((y ^ c : ℝ) : ℂ) * TauCeti.truncatedPerronKernel 1 c T -
                TauCeti.perronStep y)‖ := by
            ring_nf
        _ ≤ ‖TauCeti.truncatedPerronKernel y c T -
                ((y ^ c : ℝ) : ℂ) * TauCeti.truncatedPerronKernel 1 c T‖ +
              ‖((y ^ c : ℝ) : ℂ) * TauCeti.truncatedPerronKernel 1 c T -
                TauCeti.perronStep y‖ :=
            norm_add_le _ _
        _ ≤ ‖TauCeti.truncatedPerronKernel y c T -
                ((y ^ c : ℝ) : ℂ) * TauCeti.truncatedPerronKernel 1 c T‖ +
              (‖((y ^ c : ℝ) : ℂ) * TauCeti.truncatedPerronKernel 1 c T‖ +
                ‖TauCeti.perronStep y‖) := by
            gcongr
            exact norm_sub_le _ _
        _ = _ := by ring
    linarith
  · rw [not_le] at hsmall
    have hmin : min 1 (1 / (T * |Real.log y|)) = 1 / (T * |Real.log y|) :=
      min_eq_right ((div_le_one hTlog).mpr hsmall.le)
    rw [hmin]
    have hfar := TauCeti.norm_truncatedPerronKernel_sub_step_le hy hne hc hT
    have hpi1 : (1 : ℝ) ≤ Real.pi := by linarith [Real.pi_gt_three]
    calc ‖TauCeti.truncatedPerronKernel y c T - TauCeti.perronStep y‖
        ≤ y ^ c / (Real.pi * T * |Real.log y|) := hfar
      _ = (y ^ c / Real.pi) * (1 / (T * |Real.log y|)) := by ring
      _ ≤ (2 * y ^ c + 1) * (1 / (T * |Real.log y|)) := by
          gcongr
          have : y ^ c / Real.pi ≤ y ^ c / 1 := by gcongr
          linarith

/-- Truncated Perron formula with uniform `min 1 (1 / (T * |log (x / n)|))` smoothing on
`⌈x / 2⌉₊ ≤ n ≤ ⌊2 * x⌋₊` and `L¹` tail bound outside `[x / 2, 2 * x]`. -/
theorem norm_perronIntegral_sub_sum_min_le {a : ℕ → ℂ} {x b T : ℝ}
    (hx : 0 < x) (hb : 0 < b) (hT : 0 < T)
    (hoff : ∀ n : ℕ, a n ≠ 0 → x ≠ n) (hsum : LSeriesSummable a (b : ℂ)) :
    ‖PaperLib.LSeries.perronIntegral a 0 x b T - ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, a n‖ ≤
      (2 * (2 : ℝ) ^ b + 1) *
        (∑ n ∈ Finset.Icc ⌈x / 2⌉₊ ⌊2 * x⌋₊,
          ‖a n‖ * min 1 (1 / (T * |Real.log (x / n)|))) +
      (x ^ b / (Real.pi * Real.log 2 * T)) * ∑' n : ℕ, ‖LSeries.term a (b : ℂ) n‖ := by
  classical
  let D : ℕ → ℂ := fun n ↦
    LSeries.term a 0 n * TauCeti.truncatedPerronKernel (x / n) b T -
      LSeries.term a 0 n * TauCeti.perronStep (x / n)
  let B : ℕ → ℂ := fun n ↦ LSeries.term a 0 n * TauCeti.perronStep (x / n)
  let A : ℕ → ℂ := fun n ↦ LSeries.term a 0 n * TauCeti.truncatedPerronKernel (x / n) b T
  let G : ℕ → ℝ := fun n ↦
    (x ^ b / (Real.pi * Real.log 2 * T)) * ‖LSeries.term a (b : ℂ) n‖
  let I_mid : Finset ℕ := Finset.Icc ⌈x / 2⌉₊ ⌊2 * x⌋₊
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have htail_le : ∀ n : ℕ, n ∉ I_mid → ‖D n‖ ≤ G n := by
    intro n hn
    rcases eq_or_ne n 0 with rfl | hn0
    · simp [D, G]
    · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0)
      have hxn_pos : 0 < x / n := div_pos hx hn_pos
      have hlog_ge : Real.log 2 ≤ |Real.log (x / n)| ∧ x / n ≠ 1 := by
        simp only [I_mid, Finset.mem_Icc, not_and, not_le] at hn
        by_cases hlt : n < ⌈x / 2⌉₊
        · have hx2 : (n : ℝ) < x / 2 := Nat.lt_ceil.mp hlt
          have h2_lt : 2 < x / n := (lt_div_iff₀ hn_pos).mpr (by linarith)
          have hlog_lt : Real.log 2 < Real.log (x / n) := Real.log_lt_log two_pos h2_lt
          exact ⟨le_trans hlog_lt.le (le_abs_self _), by linarith⟩
        · have h2x_lt : 2 * x < n := Nat.lt_of_floor_lt (hn (not_lt.mp hlt))
          have hxn_half : x / n ≤ 1 / 2 := (div_le_iff₀ hn_pos).mpr (by linarith)
          have hle : Real.log (x / n) ≤ Real.log (1 / 2) := Real.log_le_log hxn_pos hxn_half
          rw [Real.log_div one_ne_zero two_ne_zero, Real.log_one, zero_sub] at hle
          refine ⟨?_, by linarith⟩
          rw [abs_of_nonpos (by linarith)]
          linarith
      have hterm0 : LSeries.term a 0 n = a n := by simp [LSeries.term_of_ne_zero hn0]
      have htermb : ‖LSeries.term a (b : ℂ) n‖ = ‖a n‖ / (n : ℝ) ^ b := by
        rw [LSeries.norm_term_eq, ite_eq_right hn0, Complex.ofReal_re]
      have hker := TauCeti.norm_truncatedPerronKernel_sub_step_le hxn_pos hlog_ge.2 hb hT
      dsimp only [D, G]
      rw [hterm0, ← mul_sub, norm_mul, htermb]
      calc ‖a n‖ * ‖TauCeti.truncatedPerronKernel (x / n) b T - TauCeti.perronStep (x / n)‖
          ≤ ‖a n‖ * ((x / n) ^ b / (Real.pi * T * |Real.log (x / n)|)) := by gcongr
        _ = ‖a n‖ * (x ^ b / (n : ℝ) ^ b / (Real.pi * T * |Real.log (x / n)|)) := by
            rw [Real.div_rpow hx.le hn_pos.le]
        _ = (x ^ b / (Real.pi * |Real.log (x / n)| * T)) * (‖a n‖ / (n : ℝ) ^ b) := by ring
        _ ≤ (x ^ b / (Real.pi * Real.log 2 * T)) * (‖a n‖ / (n : ℝ) ^ b) := by
            gcongr
            exact hlog_ge.1
  have hG_sum : Summable G := hsum.norm.mul_left _
  have hD_ev : ∀ᶠ n in Filter.atTop, ‖D n‖ ≤ G n := by
    filter_upwards [Filter.eventually_gt_atTop ⌊2 * x⌋₊] with n hn
    exact htail_le n (by simp [I_mid, Finset.mem_Icc, not_le.mpr hn])
  have hD_norm_sum : Summable fun n : ℕ ↦ ‖D n‖ :=
    Summable.of_norm_bounded_eventually_nat hG_sum (by
      filter_upwards [hD_ev] with n hn
      simpa [Real.norm_of_nonneg (norm_nonneg (D n))] using hn)
  have hD_sum : Summable D := .of_norm hD_norm_sum
  have hB_supp : ∀ n : ℕ, n ∉ Finset.Ico 1 ⌈x⌉₊ → B n = 0 := by
    intro n hn
    rcases eq_or_ne n 0 with rfl | hn0
    · simp [B]
    · have hterm0 : LSeries.term a 0 n = a n := by simp [LSeries.term_of_ne_zero hn0]
      dsimp only [B]
      rw [hterm0]
      rcases eq_or_ne (a n) 0 with han | han
      · simp [han]
      · have hge : ⌈x⌉₊ ≤ n := by
          simp only [Finset.mem_Ico, not_and, not_lt] at hn
          exact hn (Nat.pos_of_ne_zero hn0)
        have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0)
        have hlt : x < n := lt_of_le_of_ne (Nat.ceil_le.mp hge) (hoff n han)
        rw [TauCeti.perronStep_of_lt_one ((div_lt_one hn_pos).mpr hlt), mul_zero]
  have hB_sum : Summable B := summable_of_ne_finset_zero hB_supp
  have hA_sum : Summable A := by
    simpa [A, D, B] using hD_sum.add hB_sum
  have hPI : PaperLib.LSeries.perronIntegral a 0 x b T = ∑' n : ℕ, A n :=
    PaperLib.LSeries.perronIntegral_eq_tsum hx hb hT.le (by simpa using hsum)
  have hB_val : ∑' n : ℕ, B n = ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, a n := by
    rw [tsum_eq_sum hB_supp]
    have hIco : ∑ n ∈ Finset.Ico 1 ⌈x⌉₊, B n = ∑ n ∈ Finset.Ico 1 ⌈x⌉₊, a n := by
      refine Finset.sum_congr rfl fun n hn ↦ ?_
      rw [Finset.mem_Ico] at hn
      have hn0 : n ≠ 0 := Nat.one_le_iff_ne_zero.mp hn.1
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn.1
      have hterm0 : LSeries.term a 0 n = a n := by simp [LSeries.term_of_ne_zero hn0]
      dsimp only [B]
      rw [hterm0, TauCeti.perronStep_of_one_lt ((one_lt_div hn_pos).mpr (Nat.lt_ceil.mp hn.2)),
        mul_one]
    rw [hIco]
    refine Finset.sum_subset ?_ ?_
    · intro n hn
      rw [Finset.mem_Ico] at hn
      exact Finset.mem_Icc.mpr ⟨hn.1, Nat.le_floor (Nat.lt_ceil.mp hn.2).le⟩
    · intro n hn hnot
      rw [Finset.mem_Icc] at hn
      rw [Finset.mem_Ico, not_and, not_lt] at hnot
      have hge : x ≤ n := Nat.ceil_le.mp (hnot hn.1)
      have hle : (n : ℝ) ≤ x := (Nat.le_floor_iff hx.le).mp hn.2
      by_contra han
      exact hoff n han (le_antisymm hge hle)
  have hAB_sub : PaperLib.LSeries.perronIntegral a 0 x b T - ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, a n =
      ∑' n : ℕ, D n := by
    rw [hPI, ← hB_val, ← hA_sum.tsum_sub hB_sum]
  let F_head : ℕ → ℝ := fun n ↦ if n ∈ I_mid then ‖D n‖ else 0
  let F_tail : ℕ → ℝ := fun n ↦ if n ∈ I_mid then 0 else ‖D n‖
  have hF_split : (fun n : ℕ ↦ ‖D n‖) = fun n ↦ F_head n + F_tail n := by
    ext n
    dsimp [F_head, F_tail]
    split_ifs <;> ring
  have hhead_sum : Summable F_head :=
    summable_of_ne_finset_zero (s := I_mid) fun n hn ↦ by
      dsimp [F_head]
      exact ite_eq_right_iff.mpr fun h ↦ absurd h hn
  have htail_sum : Summable F_tail :=
    Summable.of_nonneg_of_le (fun n ↦ by dsimp [F_tail]; split_ifs <;> positivity)
      (fun n ↦ by
        dsimp [F_tail]
        split_ifs with hn
        · exact mul_nonneg (by positivity) (norm_nonneg _)
        · exact htail_le n hn)
      hG_sum
  have hhead_bd : ∑' n : ℕ, F_head n ≤
      (2 * (2 : ℝ) ^ b + 1) *
        (∑ n ∈ I_mid, ‖a n‖ * min 1 (1 / (T * |Real.log (x / n)|))) := by
    rw [tsum_eq_sum (s := I_mid) (fun n hn ↦ by
      dsimp [F_head]
      exact ite_eq_right_iff.mpr fun h ↦ absurd h hn)]
    have hhead_eq : ∑ n ∈ I_mid, F_head n = ∑ n ∈ I_mid, ‖D n‖ :=
      Finset.sum_congr rfl fun n hn ↦ by
        dsimp [F_head]
        exact ite_eq_left_iff.mpr fun h ↦ absurd hn h
    rw [hhead_eq, Finset.mul_sum]
    refine Finset.sum_le_sum fun n hn ↦ ?_
    have hceil1 : 1 ≤ ⌈x / 2⌉₊ := Nat.one_le_ceil_iff.mpr (by positivity)
    have hn_lo : ⌈x / 2⌉₊ ≤ n := (Finset.mem_Icc.mp hn).1
    have hn1 : 1 ≤ n := hceil1.trans hn_lo
    have hn0 : n ≠ 0 := Nat.one_le_iff_ne_zero.mp hn1
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
    have hxn_le2 : x / n ≤ 2 := by
      have hx2 : x / 2 ≤ (n : ℝ) := Nat.ceil_le.mp hn_lo
      exact (div_le_iff₀ hn_pos).mpr (by linarith)
    have hpow_le : (x / n) ^ b ≤ (2 : ℝ) ^ b :=
      Real.rpow_le_rpow (by positivity) hxn_le2 hb.le
    have hterm0 : LSeries.term a 0 n = a n := by simp [LSeries.term_of_ne_zero hn0]
    dsimp only [D]
    rw [hterm0, ← mul_sub, norm_mul]
    rcases eq_or_ne (a n) 0 with han | han
    · simp [han]
    · have hxn_ne : x / n ≠ 1 := fun h ↦ hoff n han ((div_eq_one_iff_eq hn_pos.ne').mp h)
      have hker := norm_truncatedPerronKernel_sub_step_min_le (div_pos hx hn_pos) hxn_ne hb hT
      have hmin_nn : 0 ≤ min 1 (1 / (T * |Real.log (x / n)|)) := by positivity
      calc ‖a n‖ * ‖TauCeti.truncatedPerronKernel (x / n) b T - TauCeti.perronStep (x / n)‖
          ≤ ‖a n‖ * ((2 * (x / n) ^ b + 1) * min 1 (1 / (T * |Real.log (x / n)|))) := by gcongr
        _ ≤ ‖a n‖ * ((2 * (2 : ℝ) ^ b + 1) * min 1 (1 / (T * |Real.log (x / n)|))) := by gcongr
        _ = (2 * (2 : ℝ) ^ b + 1) * (‖a n‖ * min 1 (1 / (T * |Real.log (x / n)|))) := by ring
  have htail_bd : ∑' n : ℕ, F_tail n ≤
      (x ^ b / (Real.pi * Real.log 2 * T)) * ∑' n : ℕ, ‖LSeries.term a (b : ℂ) n‖ := by
    calc ∑' n : ℕ, F_tail n
        ≤ ∑' n : ℕ, G n := Summable.tsum_le_tsum (fun n ↦ by
            dsimp [F_tail]
            split_ifs with hn
            · exact mul_nonneg (by positivity) (norm_nonneg _)
            · exact htail_le n hn) htail_sum hG_sum
      _ = (x ^ b / (Real.pi * Real.log 2 * T)) * ∑' n : ℕ, ‖LSeries.term a (b : ℂ) n‖ :=
          tsum_mul_left
  calc ‖PaperLib.LSeries.perronIntegral a 0 x b T - ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, a n‖
      = ‖∑' n : ℕ, D n‖ := by rw [hAB_sub]
    _ ≤ ∑' n : ℕ, ‖D n‖ := norm_tsum_le_tsum_norm hD_norm_sum
    _ = ∑' n : ℕ, F_head n + ∑' n : ℕ, F_tail n := by
        rw [hF_split]
        exact hhead_sum.tsum_add htail_sum
    _ ≤ (2 * (2 : ℝ) ^ b + 1) *
          (∑ n ∈ I_mid, ‖a n‖ * min 1 (1 / (T * |Real.log (x / n)|))) +
        (x ^ b / (Real.pi * Real.log 2 * T)) * ∑' n : ℕ, ‖LSeries.term a (b : ℂ) n‖ :=
        add_le_add hhead_bd htail_bd

/-! ### Dyadic near-diagonal Perron sum bound and contour representation -/

private lemma inv_T_mul_abs_log_div_le {x n T : ℝ}
    (hx : 0 < x) (hn_lo : x / 2 ≤ n) (hn_hi : n ≤ 2 * x) (hne : x ≠ n) (hT : 0 < T) :
    1 / (T * |Real.log (x / n)|) ≤ 2 * x / (T * |x - n|) := by
  have hn_pos : 0 < n := by linarith
  have hdiv_pos : 0 < x / n := div_pos hx hn_pos
  have hinv_pos : 0 < n / x := div_pos hn_pos hx
  have hlog_ge : |x - n| / (2 * x) ≤ |Real.log (x / n)| := by
    rcases lt_or_gt_of_ne hne with hxn | hnx
    · rw [abs_of_neg (sub_neg.mpr hxn)]
      have h1 := Real.one_sub_inv_le_log_of_pos hinv_pos
      have hsub : 1 - (n / x)⁻¹ = (n - x) / n := by
        rw [inv_div]
        field_simp [hn_pos.ne']
      have hle1 : (n - x) / (2 * x) ≤ (n - x) / n :=
        div_le_div_of_nonneg_left (sub_nonneg.mpr hxn.le) hn_pos hn_hi
      have hlog_eq : Real.log (n / x) = -Real.log (x / n) := by
        rw [Real.log_div hn_pos.ne' hx.ne', Real.log_div hx.ne' hn_pos.ne']
        ring
      have hneg : -(x - n) = n - x := by ring
      rw [hneg]
      exact (hle1.trans (hsub ▸ h1)).trans (hlog_eq ▸ neg_le_abs _)
    · rw [abs_of_pos (sub_pos.mpr hnx)]
      have h1 := Real.one_sub_inv_le_log_of_pos hdiv_pos
      have hsub : 1 - (x / n)⁻¹ = (x - n) / x := by
        rw [inv_div]
        field_simp [hx.ne']
      have hle1 : (x - n) / (2 * x) ≤ (x - n) / x :=
        div_le_div_of_nonneg_left (sub_nonneg.mpr hnx.le) hx (by linarith)
      exact (hle1.trans (hsub ▸ h1)).trans (le_abs_self _)
  have hdiff_pos : 0 < |x - n| := abs_pos.mpr (sub_ne_zero.mpr hne)
  have hden_pos : 0 < T * (|x - n| / (2 * x)) := by positivity
  calc 1 / (T * |Real.log (x / n)|)
      ≤ 1 / (T * (|x - n| / (2 * x))) := by gcongr
    _ = 2 * x / (T * |x - n|) := by
        field_simp [hT.ne', hdiff_pos.ne', hx.ne']

private lemma dyadic_perron_mid_sum_le (K : Type*) [Field K] [NumberField K]
    (S : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 K)))
    (f : IsDedekindDomain.HeightOneSpectrum (𝓞 K) → ℕ) {c δ : ℝ}
    (hf_pos : ∀ p, p ∉ S → 1 ≤ f p) (hf_lin : HasLinearPrimeGrowth K S f c δ) :
    ∃ C_mid > (0 : ℝ), ∀ {x T : ℝ}, 2 ≤ x → 2 ≤ T → T ≤ x →
      ∑ n ∈ Finset.Icc ⌈x / 2⌉₊ ⌊2 * x⌋₊,
        incrementB K S f hf_pos hf_lin.hasFiniteSublevel n *
          min 1 (1 / (T * |Real.log (x / n)|)) ≤
      C_mid * ((x / T) * (Real.log x) ^ 2 * Real.log T + T * Real.log x +
        x ^ (1 - min δ 1) * T ^ (min δ 1) * Real.log x +
        Real.sqrt x * (Real.log x) ^ 2) := by
  classical
  obtain ⟨C_int, hC_int, hint⟩ := interval_sum_incrementB_le K S f hf_pos hf_lin
  let δ' : ℝ := min δ 1
  have hδ'0 : 0 < δ' := lt_min hf_lin.2.1 zero_lt_one
  let C_mid : ℝ := C_int * (8 / Real.log 2 + (Real.log 2)⁻¹ + 4) + 1
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  refine ⟨C_mid, by positivity, fun {x T} hx hT2 hTx ↦ ?_⟩
  have hf_sub := hf_lin.hasFiniteSublevel
  have hlogx_nn : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
  have hlogT_nn : 0 ≤ Real.log T := Real.log_nonneg (by linarith)
  let L : ℝ := x / T
  have hL1 : 1 ≤ L := (one_le_div (by linarith)).mpr hTx
  have hL_half : L ≤ x / 2 := by
    dsimp [L]
    exact div_le_div_of_nonneg_left (by positivity) two_pos hT2
  have hL2x : L ≤ 2 * x := by linarith
  let J : ℕ := Nat.log 2 ⌊T⌋₊
  let I₀ : Finset ℕ := (Finset.Icc 1 ⌊2 * x⌋₊).filter
    (fun n ↦ x - L ≤ (n : ℝ) ∧ (n : ℝ) ≤ x + L)
  let Lj : ℕ → ℝ := fun j ↦ (2 : ℝ) ^ (j + 1) * L
  let Ij : ℕ → Finset ℕ := fun j ↦ (Finset.Icc 1 ⌊2 * x⌋₊).filter
    (fun n ↦ x - Lj j ≤ (n : ℝ) ∧ (n : ℝ) ≤ x + Lj j)
  have h2J_le_T : (2 : ℝ) ^ J ≤ T := by
    have hfl1 : 1 ≤ ⌊T⌋₊ := Nat.floor_pos.mpr (by linarith)
    have hnat : 2 ^ J ≤ ⌊T⌋₊ := Nat.pow_log_le_self 2 (Nat.one_le_iff_ne_zero.mp hfl1)
    exact le_trans (by exact_mod_cast hnat) (Nat.floor_le (by linarith))
  have hT_lt_2J1 : T < (2 : ℝ) ^ (J + 1) := by
    have hnat : ⌊T⌋₊ < 2 ^ (J + 1) := Nat.lt_pow_succ_log_self one_lt_two ⌊T⌋₊
    have h1 : T < (⌊T⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one T
    have h2 : (⌊T⌋₊ : ℝ) + 1 ≤ (2 : ℝ) ^ (J + 1) := by
      exact_mod_cast (Nat.succ_le_of_lt hnat)
    linarith
  have hpt : ∀ n ∈ Finset.Icc ⌈x / 2⌉₊ ⌊2 * x⌋₊,
      incrementB K S f hf_pos hf_sub n * min 1 (1 / (T * |Real.log (x / n)|)) ≤
        (if n ∈ I₀ then incrementB K S f hf_pos hf_sub n else 0) +
          ∑ j ∈ Finset.range (J + 1),
            if n ∈ Ij j then (2 * ((2 : ℝ)⁻¹) ^ j) * incrementB K S f hf_pos hf_sub n else 0 := by
    intro n hn
    have hB_nn : 0 ≤ incrementB K S f hf_pos hf_sub n := incrementB_nonneg K S f hf_pos hf_sub n
    have hceil1 : 1 ≤ ⌈x / 2⌉₊ := Nat.one_le_ceil_iff.mpr (by positivity)
    have hn_lo_nat : ⌈x / 2⌉₊ ≤ n := (Finset.mem_Icc.mp hn).1
    have hn_hi_nat : n ≤ ⌊2 * x⌋₊ := (Finset.mem_Icc.mp hn).2
    have hn1 : 1 ≤ n := hceil1.trans hn_lo_nat
    have hn_Icc : n ∈ Finset.Icc 1 ⌊2 * x⌋₊ := Finset.mem_Icc.mpr ⟨hn1, hn_hi_nat⟩
    have hn_lo : x / 2 ≤ (n : ℝ) := Nat.ceil_le.mp hn_lo_nat
    have hn_hi : (n : ℝ) ≤ 2 * x :=
      le_trans (by exact_mod_cast hn_hi_nat) (Nat.floor_le (by linarith))
    have hdiff_le_x : |x - n| ≤ x := abs_le.mpr ⟨by linarith, by linarith⟩
    by_cases hclose : |x - n| ≤ L
    · have hnI₀ : n ∈ I₀ := by
        rw [Finset.mem_filter]
        exact ⟨hn_Icc, by linarith [(abs_le.mp hclose).2], by linarith [(abs_le.mp hclose).1]⟩
      simp only [hnI₀, ↓reduceIte]
      have hmin1 : min 1 (1 / (T * |Real.log (x / n)|)) ≤ 1 := min_le_left _ _
      have hsum_nn : 0 ≤ ∑ j ∈ Finset.range (J + 1),
          if n ∈ Ij j then (2 * ((2 : ℝ)⁻¹) ^ j) * incrementB K S f hf_pos hf_sub n else 0 :=
        Finset.sum_nonneg fun j _ ↦ by split_ifs <;> positivity
      calc incrementB K S f hf_pos hf_sub n * min 1 (1 / (T * |Real.log (x / n)|))
          ≤ incrementB K S f hf_pos hf_sub n * 1 := mul_le_mul_of_nonneg_left hmin1 hB_nn
        _ = incrementB K S f hf_pos hf_sub n := mul_one _
        _ ≤ incrementB K S f hf_pos hf_sub n + _ := le_add_of_nonneg_right hsum_nn
    · rw [not_le] at hclose
      have hne : x ≠ n := fun h ↦ by subst h; simp at hclose; linarith
      let u : ℝ := |x - n| / L
      have hu1 : 1 < u := (one_lt_div (by positivity)).mpr hclose
      have huT : u ≤ T := by
        dsimp [u, L]
        rw [div_div_eq_mul_div, div_le_iff₀ (by positivity)]
        calc |x - n| * T ≤ x * T := mul_le_mul_of_nonneg_right hdiff_le_x (by linarith)
          _ = T * x := mul_comm _ _
      let j : ℕ := Nat.log 2 ⌊u⌋₊
      have hj_le : j ≤ J := Nat.log_mono_right (Nat.floor_mono huT)
      have hj_mem : j ∈ Finset.range (J + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hj_le)
      have hfl_pos : 1 ≤ ⌊u⌋₊ := Nat.floor_pos.mpr hu1.le
      have h2j_le_u : (2 : ℝ) ^ j ≤ u := by
        have hnat : 2 ^ j ≤ ⌊u⌋₊ := Nat.pow_log_le_self 2 (Nat.one_le_iff_ne_zero.mp hfl_pos)
        exact le_trans (by exact_mod_cast hnat) (Nat.floor_le (by positivity))
      have hu_lt_2j1 : u < (2 : ℝ) ^ (j + 1) := by
        have hnat : ⌊u⌋₊ < 2 ^ (j + 1) := Nat.lt_pow_succ_log_self one_lt_two ⌊u⌋₊
        have h1 : u < (⌊u⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one u
        have h2 : (⌊u⌋₊ : ℝ) + 1 ≤ (2 : ℝ) ^ (j + 1) := by
          exact_mod_cast (Nat.succ_le_of_lt hnat)
        linarith
      have h2jL_le : (2 : ℝ) ^ j * L ≤ |x - n| := by
        have := (le_div_iff₀ (by positivity : 0 < L)).mp h2j_le_u
        simpa [u] using this
      have hle_Lj : |x - n| ≤ Lj j := by
        have := (div_lt_iff₀ (by positivity : 0 < L)).mp hu_lt_2j1
        exact this.le
      have hnIj : n ∈ Ij j := by
        rw [Finset.mem_filter]
        exact ⟨hn_Icc, by linarith [(abs_le.mp hle_Lj).2], by linarith [(abs_le.mp hle_Lj).1]⟩
      have hmin_bd : min 1 (1 / (T * |Real.log (x / n)|)) ≤ 2 * ((2 : ℝ)⁻¹) ^ j := by
        refine (min_le_right _ _).trans ?_
        have hlog_bd : 1 / (T * |Real.log (x / n)|) ≤ 2 * x / (T * |x - n|) :=
          inv_T_mul_abs_log_div_le (by linarith) hn_lo hn_hi hne (by linarith)
        have hden_pos : 0 < T * ((2 : ℝ) ^ j * L) := by positivity
        calc 1 / (T * |Real.log (x / n)|)
            ≤ 2 * x / (T * |x - n|) := hlog_bd
          _ ≤ 2 * x / (T * ((2 : ℝ) ^ j * L)) := by gcongr
          _ = 2 * ((2 : ℝ)⁻¹) ^ j := by
              dsimp [L]
              rw [inv_pow]
              have hT0 : T ≠ 0 := by linarith
              have hx0 : x ≠ 0 := by linarith
              have h2j0 : (2 : ℝ) ^ j ≠ 0 := by positivity
              field_simp [hT0, hx0, h2j0]
      have hterm_le : incrementB K S f hf_pos hf_sub n * min 1 (1 / (T * |Real.log (x / n)|)) ≤
          if n ∈ Ij j then (2 * ((2 : ℝ)⁻¹) ^ j) * incrementB K S f hf_pos hf_sub n else 0 := by
        simp only [hnIj, ↓reduceIte]
        rw [mul_comm (2 * ((2 : ℝ)⁻¹) ^ j)]
        exact mul_le_mul_of_nonneg_left hmin_bd hB_nn
      have hsingle : (if n ∈ Ij j then
            (2 * ((2 : ℝ)⁻¹) ^ j) * incrementB K S f hf_pos hf_sub n else 0) ≤
          ∑ j' ∈ Finset.range (J + 1),
            if n ∈ Ij j' then (2 * ((2 : ℝ)⁻¹) ^ j') * incrementB K S f hf_pos hf_sub n else 0 :=
        Finset.single_le_sum
          (f := fun j' ↦ if n ∈ Ij j' then
            (2 * ((2 : ℝ)⁻¹) ^ j') * incrementB K S f hf_pos hf_sub n else 0)
          (fun j' _ ↦ by
            split_ifs
            · exact mul_nonneg (by positivity) hB_nn
            · rfl)
          hj_mem
      have hI0_nn : 0 ≤ if n ∈ I₀ then incrementB K S f hf_pos hf_sub n else 0 := by
        split_ifs
        · exact hB_nn
        · rfl
      linarith
  have hmid_sub : Finset.Icc ⌈x / 2⌉₊ ⌊2 * x⌋₊ ⊆ Finset.Icc 1 ⌊2 * x⌋₊ := by
    intro n hn
    rw [Finset.mem_Icc] at hn ⊢
    exact ⟨(Nat.one_le_ceil_iff.mpr (by positivity)).trans hn.1, hn.2⟩
  have hI₀_bd : ∑ n ∈ I₀, incrementB K S f hf_pos hf_sub n ≤
      C_int * (L * (Real.log x) ^ 2 + (x / L) * Real.log x +
        x ^ (1 - δ') * T ^ δ' * Real.log x + Real.sqrt x * (Real.log x) ^ 2) := by
    have h1 := hint hx hL1 hL2x
    have hxL_eq : x / L = T := by
      dsimp [L]
      field_simp [(by linarith : T ≠ 0), (by linarith : x ≠ 0)]
    simpa [I₀, δ', hxL_eq] using h1
  have hIj_bd : ∀ j ∈ Finset.range (J + 1),
      (2 * ((2 : ℝ)⁻¹) ^ j) * (∑ n ∈ Ij j, incrementB K S f hf_pos hf_sub n) ≤
        C_int * (4 * (L * (Real.log x) ^ 2) +
          ((2 : ℝ)⁻¹) ^ j * (T * Real.log x) +
          (2 * ((2 : ℝ)⁻¹) ^ j) * (x ^ (1 - δ') * T ^ δ' * Real.log x) +
          (2 * ((2 : ℝ)⁻¹) ^ j) * (Real.sqrt x * (Real.log x) ^ 2)) := by
    intro j hj
    have hj_le : j ≤ J := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hLj1 : 1 ≤ Lj j := by
      dsimp [Lj]
      have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ (j + 1) := one_le_pow₀ (by norm_num)
      nlinarith
    have h2j_le_T : (2 : ℝ) ^ j ≤ T :=
      (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hj_le).trans h2J_le_T
    have hLj_2x : Lj j ≤ 2 * x := by
      dsimp [Lj, L]
      rw [pow_succ']
      calc 2 * (2 : ℝ) ^ j * (x / T) ≤ 2 * T * (x / T) := by gcongr
        _ = 2 * x := by field_simp [(by linarith : T ≠ 0)]
    have h1 := hint hx hLj1 hLj_2x
    have hxLj_eq : x / Lj j = ((2 : ℝ)⁻¹) ^ (j + 1) * T := by
      dsimp [Lj, L]
      rw [inv_pow]
      have h2j1 : (2 : ℝ) ^ (j + 1) ≠ 0 := by positivity
      field_simp [(by linarith : T ≠ 0), (by linarith : x ≠ 0), h2j1]
    have hxLj_le : x / Lj j ≤ T := by
      rw [hxLj_eq]
      exact mul_le_of_le_one_left (by linarith) (pow_le_one₀ (by positivity) (by norm_num))
    have hLj_rpow : (x / Lj j) ^ δ' ≤ T ^ δ' :=
      Real.rpow_le_rpow (by positivity) hxLj_le hδ'0.le
    have hfac1 :
        (2 * ((2 : ℝ)⁻¹) ^ j) * (Lj j * (Real.log x) ^ 2) = 4 * (L * (Real.log x) ^ 2) := by
      dsimp [Lj]
      rw [pow_succ', inv_pow]
      have h2j0 : (2 : ℝ) ^ j ≠ 0 := by positivity
      field_simp [h2j0]
      ring
    have hfac2 : (2 * ((2 : ℝ)⁻¹) ^ j) * ((x / Lj j) * Real.log x) ≤
        ((2 : ℝ)⁻¹) ^ j * (T * Real.log x) := by
      rw [hxLj_eq]
      have hpow_le1 : ((2 : ℝ)⁻¹) ^ j ≤ 1 := pow_le_one₀ (by positivity) (by norm_num)
      calc (2 * ((2 : ℝ)⁻¹) ^ j) * (((2 : ℝ)⁻¹) ^ (j + 1) * T * Real.log x)
          = ((2 : ℝ)⁻¹) ^ j * (((2 : ℝ)⁻¹) ^ j * (T * Real.log x)) := by
            rw [pow_succ']
            ring
        _ ≤ 1 * (((2 : ℝ)⁻¹) ^ j * (T * Real.log x)) := by gcongr
        _ = ((2 : ℝ)⁻¹) ^ j * (T * Real.log x) := one_mul _
    have hfac3 : (2 * ((2 : ℝ)⁻¹) ^ j) * (x ^ (1 - δ') * (x / Lj j) ^ δ' * Real.log x) ≤
        (2 * ((2 : ℝ)⁻¹) ^ j) * (x ^ (1 - δ') * T ^ δ' * Real.log x) := by
      gcongr
    have hsum_rhs :
        (2 * ((2 : ℝ)⁻¹) ^ j) * (Lj j * (Real.log x) ^ 2) +
          (2 * ((2 : ℝ)⁻¹) ^ j) * ((x / Lj j) * Real.log x) +
          (2 * ((2 : ℝ)⁻¹) ^ j) * (x ^ (1 - δ') * (x / Lj j) ^ δ' * Real.log x) +
          (2 * ((2 : ℝ)⁻¹) ^ j) * (Real.sqrt x * (Real.log x) ^ 2) ≤
        4 * (L * (Real.log x) ^ 2) +
          ((2 : ℝ)⁻¹) ^ j * (T * Real.log x) +
          (2 * ((2 : ℝ)⁻¹) ^ j) * (x ^ (1 - δ') * T ^ δ' * Real.log x) +
          (2 * ((2 : ℝ)⁻¹) ^ j) * (Real.sqrt x * (Real.log x) ^ 2) := by
      linarith [hfac1, hfac2, hfac3]
    calc (2 * ((2 : ℝ)⁻¹) ^ j) * (∑ n ∈ Ij j, incrementB K S f hf_pos hf_sub n)
        ≤ (2 * ((2 : ℝ)⁻¹) ^ j) * (C_int * (Lj j * (Real.log x) ^ 2 + (x / Lj j) * Real.log x +
            x ^ (1 - δ') * (x / Lj j) ^ δ' * Real.log x + Real.sqrt x * (Real.log x) ^ 2)) :=
          mul_le_mul_of_nonneg_left (by simpa [Ij, δ'] using h1) (by positivity)
      _ = C_int * ((2 * ((2 : ℝ)⁻¹) ^ j) * (Lj j * (Real.log x) ^ 2) +
            (2 * ((2 : ℝ)⁻¹) ^ j) * ((x / Lj j) * Real.log x) +
            (2 * ((2 : ℝ)⁻¹) ^ j) * (x ^ (1 - δ') * (x / Lj j) ^ δ' * Real.log x) +
            (2 * ((2 : ℝ)⁻¹) ^ j) * (Real.sqrt x * (Real.log x) ^ 2)) := by ring
      _ ≤ C_int * (4 * (L * (Real.log x) ^ 2) +
            ((2 : ℝ)⁻¹) ^ j * (T * Real.log x) +
            (2 * ((2 : ℝ)⁻¹) ^ j) * (x ^ (1 - δ') * T ^ δ' * Real.log x) +
            (2 * ((2 : ℝ)⁻¹) ^ j) * (Real.sqrt x * (Real.log x) ^ 2)) :=
          mul_le_mul_of_nonneg_left hsum_rhs hC_int.le
  have hgeom : ∑ j ∈ Finset.range (J + 1), ((2 : ℝ)⁻¹) ^ j ≤ 2 := by
    rw [geom_sum_eq (by norm_num : (2 : ℝ)⁻¹ ≠ 1)]
    have hpow_nn : 0 ≤ ((2 : ℝ)⁻¹) ^ (J + 1) := by positivity
    rw [show (((2 : ℝ)⁻¹) ^ (J + 1) - 1) / ((2 : ℝ)⁻¹ - 1) =
        2 * (1 - ((2 : ℝ)⁻¹) ^ (J + 1)) by ring]
    nlinarith
  have h2geom : 2 * ∑ j ∈ Finset.range (J + 1), ((2 : ℝ)⁻¹) ^ j ≤ 4 := by
    linarith [hgeom]
  have hJ1_le : ((J + 1 : ℕ) : ℝ) ≤ (2 / Real.log 2) * Real.log T := by
    have hlogJ : (J : ℝ) * Real.log 2 ≤ Real.log T := by
      simpa [Real.log_pow] using Real.log_le_log (by positivity) h2J_le_T
    have hJ_le : (J : ℝ) ≤ Real.log T / Real.log 2 := (le_div_iff₀ hlog2).mpr hlogJ
    have h1_le : 1 ≤ Real.log T / Real.log 2 := (one_le_div hlog2).mpr (Real.log_le_log two_pos hT2)
    rw [Nat.cast_add, Nat.cast_one]
    calc (J : ℝ) + 1 ≤ Real.log T / Real.log 2 + Real.log T / Real.log 2 := add_le_add hJ_le h1_le
      _ = (2 / Real.log 2) * Real.log T := by ring
  have hsum_step :
      ∑ n ∈ Finset.Icc ⌈x / 2⌉₊ ⌊2 * x⌋₊,
        incrementB K S f hf_pos hf_sub n * min 1 (1 / (T * |Real.log (x / n)|)) ≤
      (∑ n ∈ I₀, incrementB K S f hf_pos hf_sub n) +
        ∑ j ∈ Finset.range (J + 1),
          (2 * ((2 : ℝ)⁻¹) ^ j) * (∑ n ∈ Ij j, incrementB K S f hf_pos hf_sub n) := by
    calc ∑ n ∈ Finset.Icc ⌈x / 2⌉₊ ⌊2 * x⌋₊,
          incrementB K S f hf_pos hf_sub n * min 1 (1 / (T * |Real.log (x / n)|))
        ≤ ∑ n ∈ Finset.Icc ⌈x / 2⌉₊ ⌊2 * x⌋₊,
            ((if n ∈ I₀ then incrementB K S f hf_pos hf_sub n else 0) +
              ∑ j ∈ Finset.range (J + 1),
                if n ∈ Ij j then (2 * ((2 : ℝ)⁻¹) ^ j) * incrementB K S f hf_pos hf_sub n else 0) :=
          Finset.sum_le_sum hpt
      _ ≤ ∑ n ∈ Finset.Icc 1 ⌊2 * x⌋₊,
            ((if n ∈ I₀ then incrementB K S f hf_pos hf_sub n else 0) +
              ∑ j ∈ Finset.range (J + 1),
                if n ∈ Ij j then (2 * ((2 : ℝ)⁻¹) ^ j) * incrementB K S f hf_pos hf_sub n else 0) :=
          Finset.sum_le_sum_of_subset_of_nonneg hmid_sub fun n _ _ ↦ by
            refine add_nonneg ?_ ?_
            · split_ifs
              · exact incrementB_nonneg K S f hf_pos hf_sub n
              · rfl
            · refine Finset.sum_nonneg fun j _ ↦ ?_
              split_ifs
              · exact mul_nonneg (by positivity) (incrementB_nonneg K S f hf_pos hf_sub n)
              · rfl
      _ = (∑ n ∈ Finset.Icc 1 ⌊2 * x⌋₊,
            if n ∈ I₀ then incrementB K S f hf_pos hf_sub n else 0) +
          ∑ j ∈ Finset.range (J + 1),
            ∑ n ∈ Finset.Icc 1 ⌊2 * x⌋₊,
              if n ∈ Ij j then (2 * ((2 : ℝ)⁻¹) ^ j) * incrementB K S f hf_pos hf_sub n else 0 := by
          rw [Finset.sum_add_distrib, Finset.sum_comm]
      _ = (∑ n ∈ I₀, incrementB K S f hf_pos hf_sub n) +
            ∑ j ∈ Finset.range (J + 1),
              (2 * ((2 : ℝ)⁻¹) ^ j) * (∑ n ∈ Ij j, incrementB K S f hf_pos hf_sub n) := by
          congr 1
          · rw [← Finset.sum_filter]
            refine Finset.sum_congr ?_ fun _ _ ↦ rfl
            ext n
            simp [I₀]
          · refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [← Finset.sum_filter, ← Finset.mul_sum]
            refine congrArg _ (Finset.sum_congr ?_ fun _ _ ↦ rfl)
            ext n
            simp [Ij]
  have hsum_Ij :
      ∑ j ∈ Finset.range (J + 1),
        (2 * ((2 : ℝ)⁻¹) ^ j) * (∑ n ∈ Ij j, incrementB K S f hf_pos hf_sub n) ≤
      C_int * ((8 / Real.log 2) * (L * (Real.log x) ^ 2 * Real.log T) +
        2 * (T * Real.log x) + 4 * (x ^ (1 - δ') * T ^ δ' * Real.log x) +
        4 * (Real.sqrt x * (Real.log x) ^ 2)) := by
    calc ∑ j ∈ Finset.range (J + 1),
          (2 * ((2 : ℝ)⁻¹) ^ j) * (∑ n ∈ Ij j, incrementB K S f hf_pos hf_sub n)
        ≤ ∑ j ∈ Finset.range (J + 1),
            C_int * (4 * (L * (Real.log x) ^ 2) +
              ((2 : ℝ)⁻¹) ^ j * (T * Real.log x) +
              (2 * ((2 : ℝ)⁻¹) ^ j) * (x ^ (1 - δ') * T ^ δ' * Real.log x) +
              (2 * ((2 : ℝ)⁻¹) ^ j) * (Real.sqrt x * (Real.log x) ^ 2)) :=
          Finset.sum_le_sum hIj_bd
      _ = C_int * (((J + 1 : ℕ) : ℝ) * (4 * (L * (Real.log x) ^ 2)) +
            (∑ j ∈ Finset.range (J + 1), ((2 : ℝ)⁻¹) ^ j) * (T * Real.log x) +
            (2 * ∑ j ∈ Finset.range (J + 1), ((2 : ℝ)⁻¹) ^ j) *
              (x ^ (1 - δ') * T ^ δ' * Real.log x) +
            (2 * ∑ j ∈ Finset.range (J + 1), ((2 : ℝ)⁻¹) ^ j) *
              (Real.sqrt x * (Real.log x) ^ 2)) := by
          rw [← Finset.mul_sum]
          congr 1
          simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
            ← Finset.sum_mul, ← Finset.mul_sum, mul_assoc]
      _ ≤ C_int * (((2 / Real.log 2) * Real.log T) * (4 * (L * (Real.log x) ^ 2)) +
            2 * (T * Real.log x) + 4 * (x ^ (1 - δ') * T ^ δ' * Real.log x) +
            4 * (Real.sqrt x * (Real.log x) ^ 2)) := by
          have h1 : 0 ≤ L * (Real.log x) ^ 2 := by positivity
          have h2 : 0 ≤ T * Real.log x := by positivity
          have h3 : 0 ≤ x ^ (1 - δ') * T ^ δ' * Real.log x := by positivity
          have h4 : 0 ≤ Real.sqrt x * (Real.log x) ^ 2 := by positivity
          gcongr
      _ = C_int * ((8 / Real.log 2) * (L * (Real.log x) ^ 2 * Real.log T) +
            2 * (T * Real.log x) + 4 * (x ^ (1 - δ') * T ^ δ' * Real.log x) +
            4 * (Real.sqrt x * (Real.log x) ^ 2)) := by ring
  have hL_logT : L * (Real.log x) ^ 2 ≤ (Real.log 2)⁻¹ * (L * (Real.log x) ^ 2 * Real.log T) := by
    have h1 : 1 ≤ (Real.log 2)⁻¹ * Real.log T := one_le_inv_log_two_mul_log hT2
    calc L * (Real.log x) ^ 2 = (L * (Real.log x) ^ 2) * 1 := (mul_one _).symm
      _ ≤ (L * (Real.log x) ^ 2) * ((Real.log 2)⁻¹ * Real.log T) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = (Real.log 2)⁻¹ * (L * (Real.log x) ^ 2 * Real.log T) := by ring
  have hI₀_bd' : ∑ n ∈ I₀, incrementB K S f hf_pos hf_sub n ≤
      C_int * ((Real.log 2)⁻¹ * (L * (Real.log x) ^ 2 * Real.log T) +
        T * Real.log x + x ^ (1 - δ') * T ^ δ' * Real.log x +
        Real.sqrt x * (Real.log x) ^ 2) := by
    refine hI₀_bd.trans ?_
    have hxL_eq : x / L = T := by
      dsimp [L]
      field_simp [(by linarith : T ≠ 0), (by linarith : x ≠ 0)]
    rw [hxL_eq]
    gcongr
  have htotal :
      ∑ n ∈ Finset.Icc ⌈x / 2⌉₊ ⌊2 * x⌋₊,
        incrementB K S f hf_pos hf_sub n * min 1 (1 / (T * |Real.log (x / n)|)) ≤
      C_int * ((8 / Real.log 2 + (Real.log 2)⁻¹) * (L * (Real.log x) ^ 2 * Real.log T) +
        3 * (T * Real.log x) + 5 * (x ^ (1 - δ') * T ^ δ' * Real.log x) +
        5 * (Real.sqrt x * (Real.log x) ^ 2)) := by
    calc ∑ n ∈ Finset.Icc ⌈x / 2⌉₊ ⌊2 * x⌋₊,
          incrementB K S f hf_pos hf_sub n * min 1 (1 / (T * |Real.log (x / n)|))
        ≤ (∑ n ∈ I₀, incrementB K S f hf_pos hf_sub n) +
            ∑ j ∈ Finset.range (J + 1),
              (2 * ((2 : ℝ)⁻¹) ^ j) * (∑ n ∈ Ij j, incrementB K S f hf_pos hf_sub n) := hsum_step
      _ ≤ C_int * ((Real.log 2)⁻¹ * (L * (Real.log x) ^ 2 * Real.log T) +
            T * Real.log x + x ^ (1 - δ') * T ^ δ' * Real.log x +
            Real.sqrt x * (Real.log x) ^ 2) +
          C_int * ((8 / Real.log 2) * (L * (Real.log x) ^ 2 * Real.log T) +
            2 * (T * Real.log x) + 4 * (x ^ (1 - δ') * T ^ δ' * Real.log x) +
            4 * (Real.sqrt x * (Real.log x) ^ 2)) := add_le_add hI₀_bd' hsum_Ij
      _ = _ := by ring
  refine htotal.trans ?_
  have ht1 : 0 ≤ L * (Real.log x) ^ 2 * Real.log T := by positivity
  have ht2 : 0 ≤ T * Real.log x := by positivity
  have ht3 : 0 ≤ x ^ (1 - δ') * T ^ δ' * Real.log x := by positivity
  have ht4 : 0 ≤ Real.sqrt x * (Real.log x) ^ 2 := by positivity
  have hc1 : C_int * (8 / Real.log 2 + (Real.log 2)⁻¹) ≤ C_mid := by
    dsimp [C_mid]
    linarith [mul_nonneg hC_int.le (by positivity : (0 : ℝ) ≤ 4)]
  have hc2 : C_int * 3 ≤ C_mid := by
    dsimp [C_mid]
    have h8 : 0 ≤ 8 / Real.log 2 + (Real.log 2)⁻¹ := by positivity
    nlinarith
  have hc3 : C_int * 5 ≤ C_mid := by
    dsimp [C_mid]
    have hlog2_le : Real.log 2 ≤ 1 := Real.log_two_lt_d9.le.trans (by norm_num)
    have hinv : 1 ≤ (Real.log 2)⁻¹ := one_le_inv_iff₀.mpr ⟨hlog2, hlog2_le⟩
    have h8 : 1 ≤ 8 / Real.log 2 := (one_le_div hlog2).mpr (hlog2_le.trans (by norm_num))
    have h5 : (5 : ℝ) ≤ 8 / Real.log 2 + (Real.log 2)⁻¹ + 4 := by linarith
    nlinarith
  calc C_int * ((8 / Real.log 2 + (Real.log 2)⁻¹) * (L * (Real.log x) ^ 2 * Real.log T) +
        3 * (T * Real.log x) + 5 * (x ^ (1 - δ') * T ^ δ' * Real.log x) +
        5 * (Real.sqrt x * (Real.log x) ^ 2))
      = (C_int * (8 / Real.log 2 + (Real.log 2)⁻¹)) * (L * (Real.log x) ^ 2 * Real.log T) +
        (C_int * 3) * (T * Real.log x) +
        (C_int * 5) * (x ^ (1 - δ') * T ^ δ' * Real.log x) +
        (C_int * 5) * (Real.sqrt x * (Real.log x) ^ 2) := by ring
    _ ≤ C_mid * (L * (Real.log x) ^ 2 * Real.log T) +
        C_mid * (T * Real.log x) +
        C_mid * (x ^ (1 - δ') * T ^ δ' * Real.log x) +
        C_mid * (Real.sqrt x * (Real.log x) ^ 2) := by gcongr
    _ = C_mid * ((x / T) * (Real.log x) ^ 2 * Real.log T + T * Real.log x +
          x ^ (1 - δ') * T ^ δ' * Real.log x + Real.sqrt x * (Real.log x) ^ 2) := by
        dsimp [L]
        ring

private lemma tsum_norm_lseries_term_ofReal {g : ℕ → ℝ} (hg : ∀ n : ℕ, 0 ≤ g n) {b : ℝ}
    (hsum : LSeriesSummable (fun n ↦ (g n : ℂ)) (b : ℂ)) :
    (∑' n : ℕ, ‖LSeries.term (fun n ↦ (g n : ℂ)) (b : ℂ) n‖) =
      (LSeries (fun n ↦ (g n : ℂ)) (b : ℂ)).re := by
  have hterm_re : ∀ n : ℕ,
      ‖LSeries.term (fun n ↦ (g n : ℂ)) (b : ℂ) n‖ =
        (LSeries.term (fun n ↦ (g n : ℂ)) (b : ℂ) n).re := by
    intro n
    rcases eq_or_ne n 0 with rfl | hn0
    · simp
    · rw [LSeries.term_of_ne_zero hn0, ← Complex.ofReal_natCast,
        ← Complex.ofReal_cpow (Nat.cast_nonneg n), ← Complex.ofReal_div, Complex.norm_real,
        Complex.ofReal_re, Real.norm_of_nonneg (div_nonneg (hg n) (by positivity))]
  simp_rw [hterm_re]
  have hmap := Complex.reCLM.map_tsum hsum
  simp only [Complex.reCLM_apply] at hmap
  exact hmap.symm

private lemma dirichletSeriesD_lseriesSummable_and_tsum_norm (K : Type*) [Field K] [NumberField K]
    (S : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 K)))
    (f : IsDedekindDomain.HeightOneSpectrum (𝓞 K) → ℕ) {c δ : ℝ}
    (hf_pos : ∀ p, p ∉ (S : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 K))) → 1 ≤ f p)
    (hf_sub : HasFiniteSublevel K (S : Set _) f)
    (hf_lin : HasLinearPrimeGrowth K S f c δ) {b : ℝ} (hb : 1 < b) :
    LSeriesSummable (fun n ↦ (incrementB K (S : Set _) f hf_pos hf_sub n : ℂ))
        (b : ℂ) ∧
      (∑' n : ℕ, ‖LSeries.term
          (fun n ↦ (incrementB K (S : Set _) f hf_pos hf_sub n : ℂ))
          (b : ℂ) n‖) =
        (dirichletSeriesD K (S : Set _) f hf_pos hf_sub (b : ℂ)).re := by
  have hbC : 1 < ((b : ℝ) : ℂ).re := by simpa using hb
  have hLsum := (prop_dirichlet K (S : Set _) f hf_pos hf_sub hbC
    (hf_lin.summable_log_mul_rpow_neg hbC)).1
  have hg := incrementB_nonneg K (S : Set _) f hf_pos hf_sub
  have hts := tsum_norm_lseries_term_ofReal hg hLsum
  refine ⟨hLsum, ?_⟩
  rw [dirichletSeriesD_def]
  exact hts

private lemma exists_dirichletSeriesD_re_le_inv_sub_sq (K : Type*) [Field K] [NumberField K]
    (S : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 K)))
    (f : IsDedekindDomain.HeightOneSpectrum (𝓞 K) → ℕ) {c δ : ℝ}
    (hf_pos : ∀ p, p ∉ (S : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 K))) → 1 ≤ f p)
    (hf_sub : HasFiniteSublevel K (S : Set _) f)
    (hf_lin : HasLinearPrimeGrowth K S f c δ) :
    ∃ C_D > (0 : ℝ), ∀ {b : ℝ}, 1 < b → b ≤ 3 →
      (dirichletSeriesD K (S : Set _) f hf_pos hf_sub (b : ℂ)).re ≤
        C_D * (b - 1) ^ (-2 : ℝ) := by
  have hbig := dirichletSeriesD_isBigO_inv_sub_sq_nhdsGT K S f hf_pos hf_sub hf_lin
  rw [Asymptotics.isBigO_iff] at hbig
  obtain ⟨C₁, hC₁_ev⟩ := hbig
  obtain ⟨ε, hε, hε_mem⟩ := Metric.mem_nhdsWithin_iff.mp hC₁_ev
  let σ₁ : ℝ := min (1 + ε / 2) 3
  have hσ₁_gt1 : 1 < σ₁ := lt_min (by linarith) (by norm_num)
  have hσ₁_le3 : σ₁ ≤ 3 := min_le_right _ _
  have hcont : ContinuousOn
      (fun b : ℝ ↦ dirichletSeriesDCont K S f c (b : ℂ)) (Set.Icc σ₁ 3) := by
    intro b hb
    have hb_gt1 : 1 < b := lt_of_lt_of_le hσ₁_gt1 hb.1
    have hb_max : max (1 - δ) 0 < ((b : ℂ)).re := by
      simpa using max_lt (by linarith [hf_lin.2.1]) (by linarith)
    have hb1 : (b : ℂ) ≠ 1 := by exact_mod_cast hb_gt1.ne'
    have hzeta : dedekindZetaSC K S (b : ℂ) ≠ 0 :=
      dedekindZetaSC_ne_zero_of_one_le_re K S (by simpa using hb_gt1.le) hb1
    exact ((analyticAt_dirichletSeriesDCont K S f hf_pos hf_lin hb_max hb1
      hzeta).continuousAt.comp Complex.continuous_ofReal.continuousAt).continuousWithinAt
  obtain ⟨M₂, hM₂⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
  let C_D : ℝ := max (max C₁ 0) (4 * max M₂ 0) + 1
  refine ⟨C_D, by positivity, fun {b} hb1 hb3 ↦ ?_⟩
  have hre_le : (dirichletSeriesD K (S : Set _) f hf_pos hf_sub (b : ℂ)).re ≤
      ‖dirichletSeriesD K (S : Set _) f hf_pos hf_sub (b : ℂ)‖ :=
    Complex.re_le_norm _
  have hb_pos : 0 < b - 1 := sub_pos.mpr hb1
  have hrpow_eq : (b - 1) ^ (-2 : ℝ) = ((b - 1) ^ (-2 : ℤ) : ℝ) := by
    rw [show (-2 : ℝ) = ((-2 : ℤ) : ℝ) by norm_num, Real.rpow_intCast]
  by_cases hlt : b < σ₁
  · have hmem : b ∈ Metric.ball (1 : ℝ) ε ∩ Set.Ioi (1 : ℝ) := by
      refine ⟨?_, hb1⟩
      rw [Metric.mem_ball, Real.dist_eq, abs_of_pos hb_pos]
      have h1 : b < 1 + ε / 2 := lt_of_lt_of_le hlt (min_le_left _ _)
      linarith
    have hbd := hε_mem hmem
    dsimp only [Set.mem_ofPred_eq] at hbd
    rw [Real.norm_of_nonneg (zpow_nonneg hb_pos.le (-2 : ℤ)), ← hrpow_eq] at hbd
    have hC₁_le : C₁ ≤ C_D := by
      dsimp [C_D]
      linarith [(le_max_left C₁ 0).trans (le_max_left (max C₁ 0) (4 * max M₂ 0))]
    exact hre_le.trans (hbd.trans (mul_le_mul_of_nonneg_right hC₁_le (by positivity)))
  · rw [not_lt] at hlt
    have hM := hM₂ b ⟨hlt, hb3⟩
    rw [dirichletSeriesDCont_eq_dirichletSeriesD K S f hf_pos hf_sub hf_lin
      (by simpa using hb1)] at hM
    have hinv_ge : (1 / 4 : ℝ) ≤ (b - 1) ^ (-2 : ℝ) := by
      rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hb_pos.le,
        Real.rpow_natCast, one_div]
      refine inv_anti₀ (sq_pos_of_pos hb_pos) ?_
      have hb_sub2 : b - 1 ≤ 2 := by linarith
      nlinarith
    have hM_nn : M₂ ≤ 4 * max M₂ 0 * (b - 1) ^ (-2 : ℝ) := by
      calc M₂ ≤ max M₂ 0 := le_max_left _ _
        _ = (4 * max M₂ 0) * (1 / 4) := by ring
        _ ≤ (4 * max M₂ 0) * (b - 1) ^ (-2 : ℝ) := by gcongr
    have hC2_le : 4 * max M₂ 0 ≤ C_D := by
      dsimp [C_D]
      linarith [le_max_right (max C₁ 0) (4 * max M₂ 0)]
    exact hre_le.trans (hM.trans (hM_nn.trans (mul_le_mul_of_nonneg_right hC2_le (by positivity))))

/-- Identification of `PaperLib.LSeries.perronIntegral` of `incrementB` with the contour integral of
`dirichletSeriesDCont K S f c (u) * (x ^ u / u)` along the vertical segment `Re(u) = b > 1`. -/
theorem perronIntegral_incrementB_eq_contour (K : Type*) [Field K] [NumberField K]
    (S : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 K)))
    (f : IsDedekindDomain.HeightOneSpectrum (𝓞 K) → ℕ) {c δ : ℝ}
    (hf_pos : ∀ p, p ∉ (S : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 K))) → 1 ≤ f p)
    (hf_sub : HasFiniteSublevel K (S : Set _) f)
    (hf_lin : HasLinearPrimeGrowth K S f c δ) {x b T : ℝ} (hb : 1 < b) :
    PaperLib.LSeries.perronIntegral
        (fun n ↦ (incrementB K (S : Set _) f hf_pos hf_sub n : ℂ)) 0 x b T =
      ((2 * Real.pi : ℝ) : ℂ)⁻¹ * ∫ t in -T..T,
        dirichletSeriesDCont K S f c ((b : ℂ) + (t : ℂ) * Complex.I) *
          ((x : ℂ) ^ ((b : ℂ) + (t : ℂ) * Complex.I) /
            ((b : ℂ) + (t : ℂ) * Complex.I)) := by
  rw [PaperLib.LSeries.perronIntegral_def]
  congr 1
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  rw [TauCeti.perronIntegrand_def, zero_add]
  have hD := dirichletSeriesDCont_eq_dirichletSeriesD K S f hf_pos hf_sub hf_lin
    (by simpa using hb : 1 < ((b : ℂ) + (t : ℂ) * Complex.I).re)
  rw [← dirichletSeriesD_def, ← hD]

private lemma prop_perron_halfInt_core {g : ℕ → ℝ} (hg : ∀ n : ℕ, 0 ≤ g n)
    {x b T C_mid δ D_re : ℝ} (hx : 2 ≤ x) (hb1 : 1 < b) (hb3 : b ≤ 3) (hT2 : 2 ≤ T)
    (_hC_mid : 0 < C_mid)
    (hoff : ∀ n : ℕ, (g n : ℂ) ≠ 0 → x ≠ n)
    (hLsum : LSeriesSummable (fun n ↦ (g n : ℂ)) (b : ℂ))
    (htsum : (∑' n : ℕ, ‖LSeries.term (fun n ↦ (g n : ℂ)) (b : ℂ) n‖) = D_re)
    (hmid_bd :
      ∑ n ∈ Finset.Icc ⌈x / 2⌉₊ ⌊2 * x⌋₊,
        g n * min 1 (1 / (T * |Real.log (x / n)|)) ≤
      C_mid * ((x / T) * (Real.log x) ^ 2 * Real.log T + T * Real.log x +
        x ^ (1 - min δ 1) * T ^ (min δ 1) * Real.log x +
        Real.sqrt x * (Real.log x) ^ 2)) :
    ‖PaperLib.LSeries.perronIntegral (fun n ↦ (g n : ℂ)) 0 x b T -
        ((∑ n ∈ Finset.Icc 1 ⌊x⌋₊, g n : ℝ) : ℂ)‖ ≤
      (max (17 * C_mid) ((Real.pi * Real.log 2)⁻¹) + 1) *
        ((x / T) * (Real.log x) ^ 2 * Real.log T + T * Real.log x +
          x ^ (1 - min δ 1) * T ^ (min δ 1) * Real.log x +
          Real.sqrt x * (Real.log x) ^ 2 + (x ^ b / T) * D_re) := by
  have hx0 : 0 < x := by linarith
  have hb0 : 0 < b := by linarith
  have hT0 : 0 < T := by linarith
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hperr := norm_perronIntegral_sub_sum_min_le hx0 hb0 hT0 hoff hLsum
  have hsum_cast :
      (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (g n : ℂ)) = ((∑ n ∈ Finset.Icc 1 ⌊x⌋₊, g n : ℝ) : ℂ) := by
    push_cast
    rfl
  rw [hsum_cast] at hperr
  have hnorm_eq : (∑ n ∈ Finset.Icc ⌈x / 2⌉₊ ⌊2 * x⌋₊,
      ‖(g n : ℂ)‖ * min 1 (1 / (T * |Real.log (x / n)|))) =
      ∑ n ∈ Finset.Icc ⌈x / 2⌉₊ ⌊2 * x⌋₊, g n * min 1 (1 / (T * |Real.log (x / n)|)) := by
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [Complex.norm_real, Real.norm_of_nonneg (hg n)]
  have h2b_le : 2 * (2 : ℝ) ^ b + 1 ≤ 17 := by
    have h1 : (2 : ℝ) ^ b ≤ (2 : ℝ) ^ (3 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le one_le_two hb3
    have h2 : (2 : ℝ) ^ (3 : ℝ) = 8 := by norm_num
    linarith
  have hmid_nn : 0 ≤ ∑ n ∈ Finset.Icc ⌈x / 2⌉₊ ⌊2 * x⌋₊,
      g n * min 1 (1 / (T * |Real.log (x / n)|)) :=
    Finset.sum_nonneg fun n _ ↦ mul_nonneg (hg n) (by positivity)
  have h17_bd : (2 * (2 : ℝ) ^ b + 1) *
      (∑ n ∈ Finset.Icc ⌈x / 2⌉₊ ⌊2 * x⌋₊,
        ‖(g n : ℂ)‖ * min 1 (1 / (T * |Real.log (x / n)|))) ≤
      (17 * C_mid) * ((x / T) * (Real.log x) ^ 2 * Real.log T + T * Real.log x +
        x ^ (1 - min δ 1) * T ^ (min δ 1) * Real.log x + Real.sqrt x * (Real.log x) ^ 2) := by
    rw [hnorm_eq]
    calc (2 * (2 : ℝ) ^ b + 1) * _ ≤ 17 * _ := mul_le_mul_of_nonneg_right h2b_le hmid_nn
      _ ≤ 17 * (C_mid * _) := mul_le_mul_of_nonneg_left hmid_bd (by norm_num)
      _ = (17 * C_mid) * _ := by ring
  have htail_eq : (x ^ b / (Real.pi * Real.log 2 * T)) *
        (∑' n : ℕ, ‖LSeries.term (fun n ↦ (g n : ℂ)) (b : ℂ) n‖) =
      (Real.pi * Real.log 2)⁻¹ * ((x ^ b / T) * D_re) := by
    rw [htsum]
    ring
  have hD_nn : 0 ≤ D_re := by
    rw [← htsum]
    exact tsum_nonneg fun _ ↦ norm_nonneg _
  set C : ℝ := max (17 * C_mid) ((Real.pi * Real.log 2)⁻¹) + 1
  have hC1 : 17 * C_mid ≤ C := by
    dsimp [C]
    linarith [le_max_left (17 * C_mid) ((Real.pi * Real.log 2)⁻¹)]
  have hC2 : (Real.pi * Real.log 2)⁻¹ ≤ C := by
    dsimp [C]
    linarith [le_max_right (17 * C_mid) ((Real.pi * Real.log 2)⁻¹)]
  have hlogx_nn : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
  have hlogT_nn : 0 ≤ Real.log T := Real.log_nonneg (by linarith)
  have ht1_nn : 0 ≤ (x / T) * (Real.log x) ^ 2 * Real.log T + T * Real.log x +
      x ^ (1 - min δ 1) * T ^ (min δ 1) * Real.log x + Real.sqrt x * (Real.log x) ^ 2 := by
    positivity
  have ht2_nn : 0 ≤ (x ^ b / T) * D_re := mul_nonneg (by positivity) hD_nn
  calc ‖PaperLib.LSeries.perronIntegral (fun n ↦ (g n : ℂ)) 0 x b T -
        ((∑ n ∈ Finset.Icc 1 ⌊x⌋₊, g n : ℝ) : ℂ)‖
      ≤ (17 * C_mid) * ((x / T) * (Real.log x) ^ 2 * Real.log T + T * Real.log x +
            x ^ (1 - min δ 1) * T ^ (min δ 1) * Real.log x + Real.sqrt x * (Real.log x) ^ 2) +
          (Real.pi * Real.log 2)⁻¹ * ((x ^ b / T) * D_re) := by
        linarith [hperr, h17_bd, htail_eq]
    _ ≤ C * ((x / T) * (Real.log x) ^ 2 * Real.log T + T * Real.log x +
            x ^ (1 - min δ 1) * T ^ (min δ 1) * Real.log x + Real.sqrt x * (Real.log x) ^ 2) +
          C * ((x ^ b / T) * D_re) := by
        gcongr
    _ = C * ((x / T) * (Real.log x) ^ 2 * Real.log T + T * Real.log x +
          x ^ (1 - min δ 1) * T ^ (min δ 1) * Real.log x +
          Real.sqrt x * (Real.log x) ^ 2 + (x ^ b / T) * D_re) := by
        ring

/-- **Truncated Perron's formula (general `b ∈ (1, 3]` half-integer form)**:
at any half-integer cutoff `x = N + 1 / 2` (`N ≥ 2`), for `1 < b ≤ 3` and `2 ≤ T ≤ x`,
the truncated Perron integral of `B_{K,f,S}` approximates `S_{K,f,S}(x)` up to the dyadic
near-diagonal error and the `L¹` tail `(x^b / T) D_{K,f,S}(b)` (supporting the alternative
contour-shift proof of `thm:main` in `MainTheorem.lean`). -/
theorem prop_perron_halfInt_general (K : Type*) [Field K] [NumberField K]
    (S : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 K)))
    (f : IsDedekindDomain.HeightOneSpectrum (𝓞 K) → ℕ) {c δ : ℝ}
    (hf_pos : ∀ p, p ∉ (S : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 K))) → 1 ≤ f p)
    (hf_lin : HasLinearPrimeGrowth K S f c δ) :
    ∃ C > (0 : ℝ), ∀ {N : ℕ}, 2 ≤ N → ∀ {b T : ℝ}, 1 < b → b ≤ 3 → 2 ≤ T → T ≤ (N : ℝ) + 1 / 2 →
      let x : ℝ := (N : ℝ) + 1 / 2
      ‖PaperLib.LSeries.perronIntegral
          (fun n ↦ (incrementB K (S : Set _) f hf_pos hf_lin.hasFiniteSublevel n : ℂ))
          0 x b T -
        (summatoryS K (S : Set _) f hf_pos hf_lin.hasFiniteSublevel x : ℂ)‖ ≤
      C * ((x / T) * (Real.log x) ^ 2 * Real.log T + T * Real.log x +
        x ^ (1 - min δ 1) * T ^ (min δ 1) * Real.log x +
        Real.sqrt x * (Real.log x) ^ 2 +
        (x ^ b / T) *
          (dirichletSeriesD K (S : Set _) f hf_pos hf_lin.hasFiniteSublevel (b : ℂ)).re) := by
  obtain ⟨C_mid, hC_mid, hmid⟩ := dyadic_perron_mid_sum_le K (S : Set _) f hf_pos hf_lin
  let C : ℝ := max (17 * C_mid) ((Real.pi * Real.log 2)⁻¹) + 1
  refine ⟨C, by positivity, fun {N} hN {b T} hb1 hb3 hT2 hTx ↦ ?_⟩
  dsimp only
  set x : ℝ := (N : ℝ) + 1 / 2
  have hx2 : 2 ≤ x := by
    have : (2 : ℝ) ≤ N := by exact_mod_cast hN
    dsimp [x]
    linarith
  have hoff : ∀ n : ℕ,
      (incrementB K (S : Set _) f hf_pos hf_lin.hasFiniteSublevel n : ℂ) ≠ 0 → x ≠ n := by
    intro n _ heq
    have h2 : (2 : ℝ) * x = ((2 * N + 1 : ℕ) : ℝ) := by
      dsimp [x]
      push_cast
      ring
    have h2'R : ((2 * N + 1 : ℕ) : ℝ) = ((2 * n : ℕ) : ℝ) := by
      rw [← h2, heq, Nat.cast_mul, Nat.cast_ofNat]
    have h2' : 2 * N + 1 = 2 * n := by exact_mod_cast h2'R
    omega
  have hg := incrementB_nonneg K (S : Set _) f hf_pos hf_lin.hasFiniteSublevel
  obtain ⟨hLsum, htsum⟩ :=
    dirichletSeriesD_lseriesSummable_and_tsum_norm K S f hf_pos hf_lin.hasFiniteSublevel hf_lin hb1
  rw [dirichletSeriesD_def] at htsum
  have hmid_x := hmid hx2 hT2 hTx
  have hcore := prop_perron_halfInt_core hg hx2 hb1 hb3 hT2 hC_mid hoff hLsum htsum hmid_x
  rw [← summatoryS_def] at hcore
  exact hcore

/-- **Truncated Perron's formula (`b = 1 + 1 / log x` specialization)**:
at half-integer cutoffs `x = N + 1 / 2` (`N ≥ 2`) and `2 ≤ T ≤ x`, the tail `(x^b / T) D(b)` is
`≪ (x / T) (log x)^2 ≪ (x / T) (log x)^2 log T`. -/
theorem prop_perron_halfInt (K : Type*) [Field K] [NumberField K]
    (S : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 K)))
    (f : IsDedekindDomain.HeightOneSpectrum (𝓞 K) → ℕ) {c δ : ℝ}
    (hf_pos : ∀ p, p ∉ (S : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 K))) → 1 ≤ f p)
    (hf_lin : HasLinearPrimeGrowth K S f c δ) :
    ∃ C > (0 : ℝ), ∀ {N : ℕ}, 2 ≤ N → ∀ {T : ℝ}, 2 ≤ T → T ≤ (N : ℝ) + 1 / 2 →
      let x : ℝ := (N : ℝ) + 1 / 2
      let b : ℝ := 1 + 1 / Real.log x
      ‖PaperLib.LSeries.perronIntegral
          (fun n ↦ (incrementB K (S : Set _) f hf_pos hf_lin.hasFiniteSublevel n : ℂ))
          0 x b T -
        (summatoryS K (S : Set _) f hf_pos hf_lin.hasFiniteSublevel x : ℂ)‖ ≤
      C * ((x / T) * (Real.log x) ^ 2 * Real.log T + T * Real.log x +
        x ^ (1 - min δ 1) * T ^ (min δ 1) * Real.log x + Real.sqrt x * (Real.log x) ^ 2) := by
  let hf_sub : HasFiniteSublevel K (S : Set _) f := hf_lin.hasFiniteSublevel
  obtain ⟨C₀, hC₀, hgen⟩ := prop_perron_halfInt_general K S f hf_pos hf_lin
  obtain ⟨C_D, hC_D, hD_bd⟩ := exists_dirichletSeriesD_re_le_inv_sub_sq K S f hf_pos hf_sub hf_lin
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  let C : ℝ := C₀ * (1 + Real.exp 1 * C_D * (Real.log 2)⁻¹)
  refine ⟨C, by positivity, fun {N} hN {T} hT2 hTx ↦ ?_⟩
  dsimp only
  set x : ℝ := (N : ℝ) + 1 / 2
  set b : ℝ := 1 + 1 / Real.log x
  have hx2 : 2 ≤ x := by
    have : (2 : ℝ) ≤ N := by exact_mod_cast hN
    dsimp [x]
    linarith
  have hx0 : 0 < x := by linarith
  have hlogx_ge : Real.log 2 ≤ Real.log x := Real.log_le_log two_pos hx2
  have hlogx_pos : 0 < Real.log x := lt_of_lt_of_le hlog2 hlogx_ge
  have hb1 : 1 < b := lt_add_of_pos_right 1 (by positivity)
  have hlog2_gt_half : (1 / 2 : ℝ) < Real.log 2 := by
    have h4 : Real.exp 1 < 4 := Real.exp_one_lt_d9.trans (by norm_num)
    have hlog := Real.log_lt_log (Real.exp_pos 1) h4
    rw [Real.log_exp, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow] at hlog
    norm_num at hlog
    linarith
  have hb3 : b ≤ 3 := by
    have h1 : 1 / Real.log x ≤ 1 / Real.log 2 := one_div_le_one_div_of_le hlog2 hlogx_ge
    have h2 : 1 / Real.log 2 < 2 := (div_lt_iff₀ hlog2).mpr (by linarith)
    dsimp [b]
    linarith
  have hxb : x ^ b = Real.exp 1 * x := by
    dsimp [b]
    rw [Real.rpow_add hx0, Real.rpow_one,
      show x ^ (1 / Real.log x) = Real.exp (Real.log x * (1 / Real.log x)) from
        Real.rpow_def_of_pos hx0 _,
      mul_one_div_cancel hlogx_pos.ne', mul_comm]
  have hDb_le : (dirichletSeriesD K (S : Set _) f hf_pos hf_sub (b : ℂ)).re ≤
      C_D * (Real.log x) ^ 2 := by
    have h1 := hD_bd hb1 hb3
    have hbsub : (b - 1) ^ (-2 : ℝ) = (Real.log x) ^ 2 := by
      rw [show b - 1 = (Real.log x)⁻¹ by dsimp [b]; ring,
        show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num,
        Real.rpow_neg (by positivity), Real.rpow_natCast, inv_pow, inv_inv]
    rwa [hbsub] at h1
  have h1_logT : 1 ≤ (Real.log 2)⁻¹ * Real.log T := one_le_inv_log_two_mul_log hT2
  have htail : (x ^ b / T) *
        (dirichletSeriesD K (S : Set _) f hf_pos hf_sub (b : ℂ)).re ≤
      (Real.exp 1 * C_D * (Real.log 2)⁻¹) * ((x / T) * (Real.log x) ^ 2 * Real.log T) := by
    calc (x ^ b / T) *
          (dirichletSeriesD K (S : Set _) f hf_pos hf_sub (b : ℂ)).re
        ≤ (Real.exp 1 * x / T) * (C_D * (Real.log x) ^ 2) := by
          rw [hxb]
          gcongr
      _ = (Real.exp 1 * C_D) * ((x / T) * (Real.log x) ^ 2 * 1) := by ring
      _ ≤ (Real.exp 1 * C_D) * ((x / T) * (Real.log x) ^ 2 * ((Real.log 2)⁻¹ * Real.log T)) := by
          gcongr
      _ = (Real.exp 1 * C_D * (Real.log 2)⁻¹) * ((x / T) * (Real.log x) ^ 2 * Real.log T) := by
          ring
  have hgen_x := hgen hN hb1 hb3 hT2 hTx
  dsimp only at hgen_x
  have hlogT_nn : 0 ≤ Real.log T := Real.log_nonneg (by linarith)
  have ht1 : 0 ≤ (x / T) * (Real.log x) ^ 2 * Real.log T := by positivity
  have ht2 : 0 ≤ T * Real.log x := by positivity
  have ht3 : 0 ≤ x ^ (1 - min δ 1) * T ^ (min δ 1) * Real.log x := by positivity
  have ht4 : 0 ≤ Real.sqrt x * (Real.log x) ^ 2 := by positivity
  have hK_nn : 0 ≤ Real.exp 1 * C_D * (Real.log 2)⁻¹ := by positivity
  refine hgen_x.trans ?_
  calc C₀ * ((x / T) * (Real.log x) ^ 2 * Real.log T + T * Real.log x +
        x ^ (1 - min δ 1) * T ^ (min δ 1) * Real.log x + Real.sqrt x * (Real.log x) ^ 2 +
        (x ^ b / T) *
          (dirichletSeriesD K (S : Set _) f hf_pos hf_sub (b : ℂ)).re)
      ≤ C₀ * ((x / T) * (Real.log x) ^ 2 * Real.log T + T * Real.log x +
          x ^ (1 - min δ 1) * T ^ (min δ 1) * Real.log x + Real.sqrt x * (Real.log x) ^ 2 +
          (Real.exp 1 * C_D * (Real.log 2)⁻¹) * ((x / T) * (Real.log x) ^ 2 * Real.log T)) := by
        gcongr
    _ ≤ C * ((x / T) * (Real.log x) ^ 2 * Real.log T + T * Real.log x +
          x ^ (1 - min δ 1) * T ^ (min δ 1) * Real.log x + Real.sqrt x * (Real.log x) ^ 2) := by
        dsimp [C]
        rw [mul_assoc C₀]
        refine mul_le_mul_of_nonneg_left ?_ hC₀.le
        linarith [mul_nonneg hK_nn ht2, mul_nonneg hK_nn ht3, mul_nonneg hK_nn ht4]

/-- Contour integral form of `prop_perron_halfInt` for `N ≥ 3` (`x = N + 1 / 2 > e`, so
`b = 1 + 1 / log x ≤ 2`). -/
theorem prop_perron_halfInt_contour (K : Type*) [Field K] [NumberField K]
    (S : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 K)))
    (f : IsDedekindDomain.HeightOneSpectrum (𝓞 K) → ℕ) {c δ : ℝ}
    (hf_pos : ∀ p, p ∉ (S : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 K))) → 1 ≤ f p)
    (hf_lin : HasLinearPrimeGrowth K S f c δ) :
    ∃ C > (0 : ℝ), ∀ {N : ℕ}, 3 ≤ N → ∀ {T : ℝ}, 2 ≤ T → T ≤ (N : ℝ) + 1 / 2 →
      let x : ℝ := (N : ℝ) + 1 / 2
      let b : ℝ := 1 + 1 / Real.log x
      1 < b ∧ b ≤ 2 ∧
      ‖((2 * Real.pi : ℝ) : ℂ)⁻¹ * (∫ t in -T..T,
            dirichletSeriesDCont K S f c ((b : ℂ) + (t : ℂ) * Complex.I) *
              ((x : ℂ) ^ ((b : ℂ) + (t : ℂ) * Complex.I) /
                ((b : ℂ) + (t : ℂ) * Complex.I))) -
          (summatoryS K (S : Set _) f hf_pos hf_lin.hasFiniteSublevel x : ℂ)‖ ≤
        C * ((x / T) * (Real.log x) ^ 2 * Real.log T + T * Real.log x +
          x ^ (1 - min δ 1) * T ^ (min δ 1) * Real.log x + Real.sqrt x * (Real.log x) ^ 2) := by
  let hf_sub : HasFiniteSublevel K (S : Set _) f := hf_lin.hasFiniteSublevel
  obtain ⟨C, hC, hperr⟩ := prop_perron_halfInt K S f hf_pos hf_lin
  refine ⟨C, hC, fun {N} hN {T} hT2 hTx ↦ ?_⟩
  dsimp only
  set x : ℝ := (N : ℝ) + 1 / 2
  set b : ℝ := 1 + 1 / Real.log x
  have hx3 : 3 ≤ x := by
    have : (3 : ℝ) ≤ N := by exact_mod_cast hN
    dsimp [x]
    linarith
  have hlogx_ge1 : 1 ≤ Real.log x := by
    have he3 : Real.exp 1 ≤ x :=
      (Real.exp_one_lt_d9.le.trans (by norm_num : (2.7182818286 : ℝ) ≤ 3)).trans hx3
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) he3
  have hb1 : 1 < b := lt_add_of_pos_right 1 (by positivity)
  have hb2 : b ≤ 2 := by
    have hinv : 1 / Real.log x ≤ 1 := div_le_one_of_le₀ hlogx_ge1 (by linarith)
    dsimp [b]
    linarith
  refine ⟨hb1, hb2, ?_⟩
  rw [← perronIntegral_incrementB_eq_contour K S f hf_pos hf_sub hf_lin hb1]
  exact hperr (by omega : 2 ≤ N) hT2 hTx

end Papers.arxiv_2603_13720

end
