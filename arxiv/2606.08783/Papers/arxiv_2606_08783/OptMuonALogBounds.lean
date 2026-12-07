module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ganzhao Yuan, "OptMuon: Closed-Loop
   Orthogonalized Momentum Methods for Stochastic Optimization with Zero-Noise Optimality",
   arXiv:2606.08783 (v2), https://arxiv.org/abs/2606.08783. Original paper copyright (c) 2026
   Ganzhao Yuan, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original author is implied. See README.md.
-/

public import Papers.arxiv_2606_08783.OptMuonAConstants

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.MeanInequalities
import Papers.arxiv_2606_08783.ScalarBounds

/-!
# Logarithmic Product and Sharp Term-4 Inequalities for OptMuon-A

Formalization of the sharp logarithmic product inequality `log_exp_add_mul_le_log_mul_log` and the
auxiliary sharp Term-4 logarithmic bound `optMuonA_log_one_add_sharp_aux` used in `lemma:bcd:MuonA`
of Ganzhao Yuan, *OptMuon: Closed-Loop Orthogonalized Momentum Methods for Stochastic Optimization
with Zero-Noise Optimality* (`arXiv:2606.08783`, v1), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2606_08783.log_exp_add_mul_le_log_mul_log`:
  $\ln(e + a b) \le \ln(e + a) \ln(e + b)$ for $a, b \ge 0$.
* `Papers.arxiv_2606_08783.optMuonA_log_one_add_sharp_aux`: sharp logarithmic bound for Term 4 in
  the proof of `lemma:bcd:MuonA`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2606_08783

open Filter Finset

private lemma exp_sub_one_mul_le_exp {t : ℝ} (ht : 0 ≤ t) :
    (Real.exp 1 - 1 - t) * Real.exp t ≤ Real.exp 1 := by
  set e := Real.exp 1
  have he_gt : (2718 / 1000 : ℝ) < e := by linarith [Real.exp_one_gt_d9]
  have he_lt : e < (2719 / 1000 : ℝ) := by linarith [Real.exp_one_lt_d9]
  have hexp : ∀ s : ℝ, 0 ≤ s → s ≤ 1 → Real.exp s ≤ 1 + (e - 1) * s := fun s hs0 hs1 ↦ by
    have h := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (1 : ℝ))
      (show (0 : ℝ) ≤ 1 - s by linarith) hs0 (by ring)
    simp only [smul_eq_mul, mul_zero, mul_one, Real.exp_zero, zero_add] at h; linarith
  by_cases ht1 : t ≤ 1
  · have h2 : Real.exp t ≤ 1 + 2 * t := by nlinarith [hexp t ht ht1]
    by_cases hneg : e - 1 - t ≤ 0
    · exact (mul_nonpos_of_nonpos_of_nonneg hneg (Real.exp_pos t).le).trans (Real.exp_pos 1).le
    · exact (mul_le_mul_of_nonneg_left h2 (not_le.mp hneg).le).trans
        (by nlinarith [sq_nonneg (t - 61 / 100)])
  · by_cases hte : t ≤ e - 1
    · set s := t - 1
      have h2 : Real.exp t ≤ e * (1 + 2 * s) := by
        rw [show t = 1 + s by ring, Real.exp_add]
        exact mul_le_mul_of_nonneg_left (by nlinarith [hexp s (by linarith) (by linarith)])
          (Real.exp_pos 1).le
      have hq : (e - 2 - s) * (1 + 2 * s) ≤ 1 := by nlinarith [sq_nonneg (s - 11 / 100)]
      have hrew : (e - 1 - t) * (e * (1 + 2 * s)) = e * ((e - 2 - s) * (1 + 2 * s)) := by
        simp only [s]; ring
      exact (mul_le_mul_of_nonneg_left h2 (by linarith)).trans
        (by rw [hrew]; exact mul_le_of_le_one_right (Real.exp_pos 1).le hq)
    · exact (mul_nonpos_of_nonpos_of_nonneg (by linarith) (Real.exp_pos t).le).trans
        (Real.exp_pos 1).le

/-- For all `a ≥ 0` and `b ≥ 0`,
`Real.log (Real.exp 1 + a * b) ≤ Real.log (Real.exp 1 + a) * Real.log (Real.exp 1 + b)`. -/
theorem log_exp_add_mul_le_log_mul_log {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Real.log (Real.exp 1 + a * b) ≤ Real.log (Real.exp 1 + a) * Real.log (Real.exp 1 + b) := by
  set e := Real.exp 1; set u := Real.log (e + a)
  have he_pos : 0 < e := Real.exp_pos 1
  have hea_pos : 0 < e + a := by linarith
  have heb_pos : 0 < e + b := by linarith
  have hu_ge : 1 ≤ u := optMuonA_one_le_log_exp_add ha
  have heu : Real.exp u = e + a := Real.exp_log hea_pos
  have hbern : 1 + u * (b / e) ≤ (1 + b / e) ^ u := by
    simpa only [mul_comm u (b / e)] using one_add_mul_self_le_rpow_one_add
      (show (-1 : ℝ) ≤ b / e by linarith [div_nonneg hb he_pos.le]) hu_ge
  have hrpow : (e + b) ^ u = e ^ u * (1 + b / e) ^ u := by
    rw [← Real.mul_rpow he_pos.le (by positivity)]; congr 1; field_simp [he_pos.ne']
  have he_rpow : e ^ u = Real.exp u := by rw [Real.rpow_def_of_pos he_pos, Real.log_exp, one_mul]
  have hmul_b : e ^ u * (1 + u * (b / e)) = e + a + u * Real.exp (u - 1) * b := by
    have h1 : Real.exp (u - 1) = (e + a) / e := by rw [Real.exp_sub, Real.exp_log hea_pos]
    rw [he_rpow, heu, h1]; field_simp [he_pos.ne']
  have hslope : a ≤ u * Real.exp (u - 1) := by
    have hdiff := exp_sub_one_mul_le_exp (sub_nonneg.mpr hu_ge)
    have ha_eq : a = e * Real.exp (u - 1) - e := by
      rw [Real.exp_sub, heu]; field_simp [he_pos.ne']; ring
    nlinarith
  have hineq : e + a * b ≤ (e + b) ^ u := by
    have h1 : e ^ u * (1 + u * (b / e)) ≤ (e + b) ^ u := by
      rw [hrpow]; exact mul_le_mul_of_nonneg_left hbern (Real.rpow_nonneg he_pos.le u)
    nlinarith [mul_le_mul_of_nonneg_right hslope hb]
  have hlog := Real.log_le_log (by positivity) hineq
  rwa [Real.log_rpow heb_pos] at hlog

private lemma rpow_le_of_pow_le {A q c : ℝ} {d n : ℕ} (hA : 0 ≤ A) (hd : d ≠ 0)
    (hq : q = (n : ℝ) / (d : ℝ)) (hpow : c ^ d ≤ A ^ n) : c ≤ A ^ q := by
  refine le_of_pow_le_pow_left₀ hd (Real.rpow_nonneg hA q) ?_
  conv_rhs => rw [← Real.rpow_natCast (A ^ q), ← Real.rpow_mul hA, hq,
    div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr hd), Real.rpow_natCast]
  exact hpow

private lemma rpow_tangent_bound {a b x sb c0 c1 : ℝ} {mp dp : ℕ} (ha_nn : 0 ≤ a)
    (hab : a < b) (hax : a ≤ x) (hxb : x ≤ b) (hdp0 : dp ≠ 0) (hdpm : dp ≤ mp)
    (hsb_nn : 0 ≤ sb) (hsb : x ≤ sb ^ 2) (hc0_pow : c0 ^ dp ≤ (2718 / 1000 + a) ^ mp)
    (hc1_pow : c1 ^ dp ≤ (2718 / 1000 + a) ^ (mp - dp))
    (hPa : 1 + 2 * (1 + sb) * (1 + a) * a ≤ c0)
    (hPb : 1 + 2 * (1 + sb) * (1 + b) * b ≤ c0 + ((mp : ℝ) / dp) * c1 * (b - a)) :
    1 + 2 * (1 + Real.sqrt x) * (1 + x) * x ≤ (Real.exp 1 + x) ^ ((mp : ℝ) / dp) := by
  set p : ℝ := (mp : ℝ) / (dp : ℝ)
  have he_gt : (2718 / 1000 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have hea_pos : 0 < Real.exp 1 + a := by linarith
  have hdp_pos : (0 : ℝ) < dp := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hdp0)
  have hp : 1 ≤ p := (one_le_div hdp_pos).mpr (Nat.cast_le.mpr hdpm)
  have hc0 : c0 ≤ (Real.exp 1 + a) ^ p := rpow_le_of_pow_le hea_pos.le hdp0 rfl
    (hc0_pow.trans (pow_le_pow_left₀ (by linarith) (by linarith) mp))
  have hc1 : c1 ≤ (Real.exp 1 + a) ^ (p - 1) := rpow_le_of_pow_le hea_pos.le hdp0
    (by simp only [p, Nat.cast_sub hdpm]; field_simp [hdp_pos.ne'])
    (hc1_pow.trans (pow_le_pow_left₀ (by linarith) (by linarith) (mp - dp)))
  have hsx : Real.sqrt x ≤ sb := Real.sqrt_le_iff.mpr ⟨hsb_nn, hsb⟩
  have h1 : 1 + 2 * (1 + Real.sqrt x) * (1 + x) * x ≤ 1 + 2 * (1 + sb) * (1 + x) * x := by
    have : 0 ≤ 2 * (1 + x) * x := by have := ha_nn.trans hax; positivity
    nlinarith
  have hP_x : 1 + 2 * (1 + sb) * (1 + x) * x ≤ c0 + p * c1 * (x - a) := by
    have hid : (b - a) * (c0 + p * c1 * (x - a) - (1 + 2 * (1 + sb) * (1 + x) * x)) =
        (b - x) * (c0 - (1 + 2 * (1 + sb) * (1 + a) * a)) +
        (x - a) * (c0 + p * c1 * (b - a) - (1 + 2 * (1 + sb) * (1 + b) * b)) +
        2 * (1 + sb) * (b - a) * (x - a) * (b - x) := by ring
    have hnn : 0 ≤ (b - a) * (c0 + p * c1 * (x - a) - (1 + 2 * (1 + sb) * (1 + x) * x)) := by
      rw [hid]; exact add_nonneg (add_nonneg (mul_nonneg (by linarith) (by linarith))
        (mul_nonneg (by linarith) (by linarith))) (by positivity)
    linarith [nonneg_of_mul_nonneg_right hnn (sub_pos.mpr hab)]
  have hbern : (Real.exp 1 + a) ^ p * (1 + p * ((x - a) / (Real.exp 1 + a))) ≤
      (Real.exp 1 + x) ^ p := by
    have hb1 := one_add_mul_self_le_rpow_one_add
      (show (-1 : ℝ) ≤ (x - a) / (Real.exp 1 + a) by
        linarith [div_nonneg (sub_nonneg.mpr hax) hea_pos.le]) hp
    have hpow : (Real.exp 1 + a) ^ p * (1 + (x - a) / (Real.exp 1 + a)) ^ p =
        (Real.exp 1 + x) ^ p := by
      rw [← Real.mul_rpow hea_pos.le (by positivity)]; congr 1; field_simp [hea_pos.ne']; ring
    rw [← hpow]; refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hea_pos.le p)
    simpa only [mul_comm ((x - a) / (Real.exp 1 + a)) p] using hb1
  have hsplit : (Real.exp 1 + a) ^ p * (1 + p * ((x - a) / (Real.exp 1 + a))) =
      (Real.exp 1 + a) ^ p + p * (Real.exp 1 + a) ^ (p - 1) * (x - a) := by
    have hr : (Real.exp 1 + a) ^ (p - 1) * (Real.exp 1 + a) = (Real.exp 1 + a) ^ p := by
      calc (Real.exp 1 + a) ^ (p - 1) * (Real.exp 1 + a)
          = (Real.exp 1 + a) ^ (p - 1) * (Real.exp 1 + a) ^ (1 : ℝ) := by rw [Real.rpow_one]
        _ = (Real.exp 1 + a) ^ p := by rw [← Real.rpow_add hea_pos, sub_add_cancel]
    calc _ = (Real.exp 1 + a) ^ p +
          p * ((Real.exp 1 + a) ^ p / (Real.exp 1 + a)) * (x - a) := by ring
      _ = _ := by rw [← hr, mul_div_cancel_right₀ _ hea_pos.ne']
  have hc_lin := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hc1 (by linarith : 0 ≤ p)) (sub_nonneg.mpr hax)
  exact h1.trans (hP_x.trans (by linarith [hsplit ▸ hbern]))

private lemma combine_UV_amgm {m n den k : ℕ} {x_min k0 x A : ℝ}
    (hnd : n < den) (hk : 1 ≤ k) (hx_nn : 0 ≤ x) (hx_min : x_min ≤ x) (hxmin_nn : 0 ≤ x_min)
    (hk0 : 0 < k0) (hA : 0 ≤ A)
    (h1A : 1 + A ≤ (Real.exp 1 + x) ^ ((2 * (m : ℝ)) / (den : ℝ)))
    (hU_num : (2719 / 1000 : ℝ) ^ (3 * den) ≤ (2718 / 1000 + x_min) ^ (4 * n))
    (hsl_num : (27183 / 10000 : ℝ) ^ m * (n : ℝ) ^ den ≤ (den : ℝ) ^ den * k0 ^ (den - n))
    (hit_num : (27183 / 10000 : ℝ) ^ m * ((den - n : ℕ) : ℝ) ^ den * k0 ^ n ≤
      (den : ℝ) ^ den * (3718 / 1000 : ℝ) ^ den) :
    Real.log (1 + A) + (3 / 2 : ℝ) * Real.log (k : ℝ) ≤
      2 * Real.log (Real.exp 1 + x) * Real.log (Real.exp 1 + (k + 1 : ℕ)) := by
  set e := Real.exp 1; set U := Real.log (e + x); set V := Real.log (e + (k + 1 : ℕ))
  set q : ℝ := (n : ℝ) / (den : ℝ)
  have he_lt3 : e < (2719 / 1000 : ℝ) := by linarith [Real.exp_one_lt_d9]
  have he_lt4 : e < (27183 / 10000 : ℝ) := by linarith [Real.exp_one_lt_d9]
  have he_gt : (2718 / 1000 : ℝ) < e := by linarith [Real.exp_one_gt_d9]
  have he_pos : 0 < e := Real.exp_pos 1; have hden0 : den ≠ 0 := by omega
  have hden_pos : (0 : ℝ) < (den : ℝ) := Nat.cast_pos.mpr (by omega)
  have hq0 : 0 ≤ q := by positivity
  have hq1 : 0 ≤ 1 - q := by rw [sub_nonneg, div_le_one hden_pos]; exact Nat.cast_le.mpr hnd.le
  have hlogA : Real.log (1 + A) ≤ (2 * (m : ℝ) / (den : ℝ)) * U := by
    have h := Real.log_le_log (by linarith) h1A; rwa [Real.log_rpow (by linarith)] at h
  have hqu : (3 / 4 : ℝ) ≤ q * U := by
    have hlg := Real.log_le_log (pow_pos he_pos _)
      ((pow_le_pow_left₀ he_pos.le he_lt3.le _).trans (hU_num.trans
        (pow_le_pow_left₀ (by linarith) (show 2718 / 1000 + x_min ≤ e + x by linarith) (4 * n))))
    rw [Real.log_pow, Real.log_exp, Real.log_pow, Nat.cast_mul, Nat.cast_mul] at hlg
    have hmul : (3 : ℝ) * (den : ℝ) ≤ 4 * (n : ℝ) * U := by push_cast at hlg; linarith
    calc (3 / 4 : ℝ) = (3 * (den : ℝ)) / (4 * (den : ℝ)) := by field_simp [hden_pos.ne']
      _ ≤ (4 * (n : ℝ) * U) / (4 * (den : ℝ)) := div_le_div_of_nonneg_right hmul (by positivity)
      _ = q * U := by simp only [q]; ring
  have hem : e ^ ((m : ℝ) / (den : ℝ)) = Real.exp ((m : ℝ) / (den : ℝ)) := by
    rw [Real.rpow_def_of_pos he_pos, Real.log_exp, one_mul]
  have hpow_e : (e ^ ((m : ℝ) / (den : ℝ))) ^ den = e ^ m := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul he_pos.le,
      div_mul_cancel₀ _ hden_pos.ne', Real.rpow_natCast]
  have he_pow_le : e ^ m ≤ (27183 / 10000 : ℝ) ^ m := pow_le_pow_left₀ he_pos.le he_lt4.le m
  have hsl : Real.exp ((m : ℝ) / (den : ℝ)) * q * k0 ^ (q - 1) ≤ 1 := by
    rw [← hem]; refine le_of_pow_le_pow_left₀ hden0 zero_le_one ?_
    have hex : (q - 1) * (den : ℝ) = -((den - n : ℕ) : ℝ) := by
      simp only [q, Nat.cast_sub hnd.le]; field_simp [hden_pos.ne']; ring
    have hpow_k : (k0 ^ (q - 1)) ^ den = (k0 ^ (den - n))⁻¹ := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hk0.le, hex, Real.rpow_neg hk0.le,
        Real.rpow_natCast]
    rw [mul_pow, mul_pow, hpow_e, hpow_k, div_pow, one_pow]
    have h2 : e ^ m * ((n : ℝ) ^ den / (den : ℝ) ^ den) * (k0 ^ (den - n))⁻¹ ≤
        ((27183 / 10000 : ℝ) ^ m * (n : ℝ) ^ den) / ((den : ℝ) ^ den * k0 ^ (den - n)) := by
      rw [show e ^ m * ((n : ℝ) ^ den / (den : ℝ) ^ den) * (k0 ^ (den - n))⁻¹ =
        (e ^ m * (n : ℝ) ^ den) / ((den : ℝ) ^ den * k0 ^ (den - n)) by ring]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right he_pow_le (by positivity))
        (by positivity)
    exact h2.trans ((div_le_one (by positivity)).mpr hsl_num)
  have hit : Real.exp ((m : ℝ) / (den : ℝ)) * (1 - q) * k0 ^ q ≤ e + 1 := by
    rw [← hem]; refine le_of_pow_le_pow_left₀ hden0 (by linarith) ?_
    have h1q : 1 - q = ((den - n : ℕ) : ℝ) / (den : ℝ) := by
      simp only [q, Nat.cast_sub hnd.le]; field_simp [hden_pos.ne']
    have hpow_k : (k0 ^ q) ^ den = k0 ^ n := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hk0.le]
      simp only [q, div_mul_cancel₀ _ hden_pos.ne', Real.rpow_natCast]
    rw [mul_pow, mul_pow, hpow_e, hpow_k, h1q, div_pow]
    have h2 : e ^ m * (((den - n : ℕ) : ℝ) ^ den / (den : ℝ) ^ den) * k0 ^ n ≤
        ((27183 / 10000 : ℝ) ^ m * ((den - n : ℕ) : ℝ) ^ den * k0 ^ n) / (den : ℝ) ^ den := by
      rw [mul_div_assoc', div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right he_pow_le (by positivity)) (by positivity)) (by positivity)
    exact h2.trans (((div_le_iff₀ (by positivity)).mpr (hit_num.trans_eq (mul_comm _ _))).trans
      (pow_le_pow_left₀ (by norm_num) (by linarith) den))
  have hamgm := Real.geom_mean_le_arith_mean2_weighted hq0 hq1
    (div_nonneg (Nat.cast_nonneg k) hk0.le) zero_le_one (add_sub_cancel q 1)
  rw [Real.one_rpow, mul_one, mul_one] at hamgm
  have hk_step : Real.exp ((m : ℝ) / (den : ℝ)) * (k : ℝ) ^ q ≤ e + (k + 1 : ℕ) := by
    have hmul := mul_le_mul_of_nonneg_left hamgm
      (mul_nonneg (Real.exp_pos ((m : ℝ) / (den : ℝ))).le (Real.rpow_nonneg hk0.le q))
    have hkq_eq : (k : ℝ) ^ q = k0 ^ q * ((k : ℝ) / k0) ^ q := by
      rw [← Real.mul_rpow hk0.le (by positivity), mul_div_cancel₀ _ hk0.ne']
    have hk0_eq : k0 ^ q * ((k : ℝ) / k0) = k0 ^ (q - 1) * (k : ℝ) := by
      have hpow : k0 ^ (q - 1) * k0 = k0 ^ q := by
        calc k0 ^ (q - 1) * k0 = k0 ^ (q - 1) * k0 ^ (1 : ℝ) := by rw [Real.rpow_one]
          _ = k0 ^ q := by rw [← Real.rpow_add hk0, sub_add_cancel]
      calc k0 ^ q * ((k : ℝ) / k0) = (k0 ^ (q - 1) * k0) * ((k : ℝ) / k0) := by rw [hpow]
        _ = k0 ^ (q - 1) * (k : ℝ) := by field_simp [hk0.ne']
    have hrew : Real.exp ((m : ℝ) / (den : ℝ)) * k0 ^ q * (q * ((k : ℝ) / k0) + (1 - q)) =
        (Real.exp ((m : ℝ) / (den : ℝ)) * q * k0 ^ (q - 1)) * (k : ℝ) +
          Real.exp ((m : ℝ) / (den : ℝ)) * (1 - q) * k0 ^ q := by
      calc _ = Real.exp ((m : ℝ) / (den : ℝ)) * q * (k0 ^ q * ((k : ℝ) / k0)) +
            Real.exp ((m : ℝ) / (den : ℝ)) * (1 - q) * k0 ^ q := by ring
        _ = _ := by rw [hk0_eq]; ring
    rw [mul_assoc, ← hkq_eq, hrew] at hmul; push_cast
    linarith [hmul, mul_le_of_le_one_left (Nat.cast_nonneg k) hsl]
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hlogV : (m : ℝ) / (den : ℝ) + q * Real.log (k : ℝ) ≤ V := by
    have h := Real.log_le_log (mul_pos (Real.exp_pos _) (Real.rpow_pos_of_pos hk_pos q)) hk_step
    rwa [Real.log_mul (Real.exp_pos _).ne' (Real.rpow_pos_of_pos hk_pos q).ne', Real.log_exp,
      Real.log_rpow hk_pos] at h
  have hlogk_nn : 0 ≤ Real.log (k : ℝ) := Real.log_nonneg (by exact_mod_cast hk)
  have hU_nn : 0 ≤ U := (optMuonA_one_le_log_exp_add hx_nn).trans' zero_le_one
  have hmulV := mul_le_mul_of_nonneg_left hlogV (by positivity : 0 ≤ 2 * U)
  have h32 := mul_le_mul_of_nonneg_right (by linarith : (3 / 2 : ℝ) ≤ 2 * (q * U)) hlogk_nn
  have hid : 2 * U * ((m : ℝ) / (den : ℝ) + q * Real.log (k : ℝ)) =
      (2 * (m : ℝ) / (den : ℝ)) * U + 2 * (q * U) * Real.log (k : ℝ) := by ring
  linarith

private lemma tangent_UV_amgm {a b sb c0 c1 k0 x : ℝ} {mp dp n k : ℕ}
    (ha_nn : 0 ≤ a) (hab : a < b) (hax : a ≤ x) (hxb : x ≤ b) (hdp0 : dp ≠ 0) (hdpm : dp ≤ mp)
    (hnd : n < 2 * dp) (hk : 1 ≤ k) (hsb_nn : 0 ≤ sb) (hsb : x ≤ sb ^ 2) (hk0 : 0 < k0)
    (hc0_pow : c0 ^ dp ≤ (2718 / 1000 + a) ^ mp)
    (hc1_pow : c1 ^ dp ≤ (2718 / 1000 + a) ^ (mp - dp))
    (hPa : 1 + 2 * (1 + sb) * (1 + a) * a ≤ c0)
    (hPb : 1 + 2 * (1 + sb) * (1 + b) * b ≤ c0 + ((mp : ℝ) / dp) * c1 * (b - a))
    (hU_num : (2719 / 1000 : ℝ) ^ (3 * (2 * dp)) ≤ (2718 / 1000 + a) ^ (4 * n))
    (hsl_num : (27183 / 10000 : ℝ) ^ mp * (n : ℝ) ^ (2 * dp) ≤
      ((2 * dp : ℕ) : ℝ) ^ (2 * dp) * k0 ^ (2 * dp - n))
    (hit_num : (27183 / 10000 : ℝ) ^ mp * ((2 * dp - n : ℕ) : ℝ) ^ (2 * dp) * k0 ^ n ≤
      ((2 * dp : ℕ) : ℝ) ^ (2 * dp) * (3718 / 1000 : ℝ) ^ (2 * dp)) :
    Real.log (1 + 2 * (1 + Real.sqrt x) * (1 + x) * x) + (3 / 2 : ℝ) * Real.log (k : ℝ) ≤
      2 * Real.log (Real.exp 1 + x) * Real.log (Real.exp 1 + (k + 1 : ℕ)) := by
  have hx_nn : 0 ≤ x := ha_nn.trans hax
  have h1A : 1 + 2 * (1 + Real.sqrt x) * (1 + x) * x ≤
      (Real.exp 1 + x) ^ ((2 * (mp : ℝ)) / ((2 * dp : ℕ) : ℝ)) := by
    have h := rpow_tangent_bound ha_nn hab hax hxb hdp0 hdpm hsb_nn hsb hc0_pow hc1_pow hPa hPb
    rwa [show (mp : ℝ) / (dp : ℝ) = (2 * (mp : ℝ)) / ((2 * dp : ℕ) : ℝ) by push_cast; ring] at h
  exact combine_UV_amgm (m := mp) (n := n) (den := 2 * dp) hnd hk hx_nn hax ha_nn hk0
    (by positivity) h1A hU_num hsl_num hit_num

/-- Sharp logarithmic inequality for the Term-4 estimate in OptMuon-A: for `k ≥ 1` and `hG ≥ 0`,
`Real.log (1 + 2 * (1 + hG) * Real.sqrt (1 + hG ^ 2) * (k * hG ^ 2) * Real.sqrt (1 + k * hG ^ 2))`
is bounded above by `2 * Real.log (Real.exp 1 + hG ^ 2) * Real.log (Real.exp 1 + (k + 1 : ℕ))`. -/
theorem optMuonA_log_one_add_sharp_aux {k : ℕ} (hk : 1 ≤ k) {hG : ℝ} (hhG : 0 ≤ hG) :
    Real.log (1 + 2 * (1 + hG) * Real.sqrt (1 + hG ^ 2) * ((k : ℝ) * hG ^ 2) *
        Real.sqrt (1 + (k : ℝ) * hG ^ 2)) ≤
      2 * Real.log (Real.exp 1 + hG ^ 2) * Real.log (Real.exp 1 + (k + 1 : ℕ)) := by
  set x := hG ^ 2; set e := Real.exp 1; set U := Real.log (e + x)
  set V := Real.log (e + (k + 1 : ℕ))
  have he_gt : (2718 / 1000 : ℝ) < e := by linarith [Real.exp_one_gt_d9]
  have he_lt : e < (2719 / 1000 : ℝ) := by linarith [Real.exp_one_lt_d9]
  have hx_nn : 0 ≤ x := sq_nonneg hG; have hk_real : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have harg_pos : 0 < 1 + 2 * (1 + hG) * Real.sqrt (1 + x) * ((k : ℝ) * x) *
      Real.sqrt (1 + (k : ℝ) * x) := by positivity
  by_cases hx1 : x ≤ 1
  · have hhG1 : hG ≤ 1 := by nlinarith
    have hprod_le : 2 * (1 + hG) * Real.sqrt (1 + x) * ((k : ℝ) * x) *
        Real.sqrt (1 + (k : ℝ) * x) ≤ x * (4 * Real.sqrt 2 * (k : ℝ) * Real.sqrt (k + 1)) := by
      have hs2 := Real.sqrt_le_sqrt (by nlinarith : 1 + (k : ℝ) * x ≤ (k : ℝ) + 1)
      have h1 : 2 * (1 + hG) * Real.sqrt (1 + x) ≤ 4 * Real.sqrt 2 := by
        have := Real.sqrt_le_sqrt (by linarith : 1 + x ≤ 2); nlinarith [Real.sqrt_nonneg (1 + x)]
      calc _ = x * ((2 * (1 + hG) * Real.sqrt (1 + x) * Real.sqrt (1 + (k : ℝ) * x)) *
              (k : ℝ)) := by ring
        _ ≤ x * ((4 * Real.sqrt 2 * Real.sqrt ((k : ℝ) + 1)) * (k : ℝ)) := by
            have := mul_le_mul h1 hs2 (Real.sqrt_nonneg _) (by positivity); gcongr
        _ = _ := by ring
    have hsq_eq : (4 * Real.sqrt 2 * (k : ℝ) * Real.sqrt ((k : ℝ) + 1)) ^ 2 =
        32 * (k : ℝ) ^ 2 * ((k : ℝ) + 1) := by
      rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt zero_le_two, Real.sq_sqrt (by positivity)]; ring
    have hU_nn : 0 ≤ U := (optMuonA_one_le_log_exp_add hx_nn).trans' zero_le_one
    by_cases hk812 : 8 ≤ k ∧ k ≤ 12
    · have hk_le12 : (k : ℝ) ≤ 12 := by exact_mod_cast hk812.2
      have hcoef : 4 * Real.sqrt 2 * (k : ℝ) * Real.sqrt ((k : ℝ) + 1) ≤ 246 := by
        refine le_of_pow_le_pow_left₀ (by norm_num : 2 ≠ 0) (by norm_num) ?_
        rw [hsq_eq]; nlinarith
      have hpoly : 1 + 246 * x ≤ (222 / 100 : ℝ) * (271 / 100 + x) ^ 4 := by
        have hdiff : (222 / 100 : ℝ) * (271 / 100 + x) ^ 4 - (1 + 246 * x) =
            97 * (x - 35 / 100) ^ 2 + (111 / 50 : ℝ) * x ^ 4 + (30081 / 1250 : ℝ) * x ^ 3 +
              (205853 / 250000 : ℝ) * x ^ 2 +
              ((534274933391 / 5000000000 : ℝ) - (17071279 / 12500000 : ℝ) * x) := by ring
        have hrem : 0 ≤ (534274933391 / 5000000000 : ℝ) -
            (17071279 / 12500000 : ℝ) * x := by linarith
        have hnn : 0 ≤ 97 * (x - 35 / 100) ^ 2 + (111 / 50 : ℝ) * x ^ 4 +
            (30081 / 1250 : ℝ) * x ^ 3 + (205853 / 250000 : ℝ) * x ^ 2 +
            ((534274933391 / 5000000000 : ℝ) - (17071279 / 12500000 : ℝ) * x) := by positivity
        linarith
      have hpow24 : (1 + 246 * x) ^ 5 ≤ (e + x) ^ 24 :=
        calc (1 + 246 * x) ^ 5 ≤ ((222 / 100 : ℝ) * (271 / 100 + x) ^ 4) ^ 5 :=
              pow_le_pow_left₀ (by positivity) hpoly 5
          _ = (222 / 100 : ℝ) ^ 5 * (271 / 100 + x) ^ 20 := by ring
          _ ≤ (271 / 100 : ℝ) ^ 4 * (271 / 100 + x) ^ 20 := by gcongr; norm_num
          _ ≤ (271 / 100 + x) ^ 4 * (271 / 100 + x) ^ 20 := by gcongr; linarith
          _ = (271 / 100 + x) ^ 24 := by ring
          _ ≤ (e + x) ^ 24 := pow_le_pow_left₀ (by positivity) (by linarith) 24
      have hstep1 : 1 + 2 * (1 + hG) * Real.sqrt (1 + x) * ((k : ℝ) * x) *
          Real.sqrt (1 + (k : ℝ) * x) ≤ 1 + 246 * x := by
        nlinarith [mul_le_mul_of_nonneg_left hcoef hx_nn]
      have hl5 := Real.log_le_log (pow_pos harg_pos 5)
        ((pow_le_pow_left₀ harg_pos.le hstep1 5).trans hpow24)
      rw [Real.log_pow, Real.log_pow] at hl5; norm_num at hl5
      have hV_ge : (12 / 5 : ℝ) ≤ V := by
        have hk8 : (8 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk812.1
        have hp : e ^ 12 ≤ (e + (k + 1 : ℕ)) ^ 5 :=
          (pow_le_pow_left₀ (Real.exp_pos 1).le he_lt.le 12).trans
            ((by norm_num : (2719 / 1000 : ℝ) ^ 12 ≤ (2718 / 1000 + 8 + 1 : ℝ) ^ 5).trans
              (pow_le_pow_left₀ (by positivity) (by push_cast; linarith) 5))
        have hlg := Real.log_le_log (pow_pos (Real.exp_pos 1) 12) hp
        rw [Real.log_pow, Real.log_exp, Real.log_pow, Nat.cast_ofNat, Nat.cast_ofNat] at hlg
        linarith
      nlinarith [mul_le_mul_of_nonneg_left hV_ge (by linarith : 0 ≤ 2 * U)]
    · have hlog_prod := (Real.log_le_log harg_pos (show 1 + 2 * (1 + hG) * Real.sqrt (1 + x) *
          ((k : ℝ) * x) * Real.sqrt (1 + (k : ℝ) * x) ≤
          1 + x * (4 * Real.sqrt 2 * (k : ℝ) * Real.sqrt (k + 1)) by linarith [hprod_le])).trans
        (log_one_add_mul_le_log_mul_log hx_nn (by positivity))
      have hsq_k : 32 * (k : ℝ) ^ 2 * ((k : ℝ) + 1) ≤
          ((k : ℝ) ^ 2 + (7436 / 1000 : ℝ) * (k : ℝ) + 11104 / 1000) ^ 2 := by
        rcases (by omega : k ≤ 7 ∨ 13 ≤ k) with hk7 | hk13
        · rcases (by omega : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7) with
            rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
        · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk13; push_cast
          have hdiff : ((m + 13 : ℝ) ^ 2 + (7436 / 1000 : ℝ) * (m + 13) + 11104 / 1000) ^ 2 -
              32 * (m + 13 : ℝ) ^ 2 * (m + 13 + 1) =
              (m : ℝ) ^ 4 + (4359 / 125 : ℝ) * m ^ 3 + (24469381 / 62500 : ℝ) * m ^ 2 +
                (45384287 / 31250 : ℝ) * m + (55671249 / 62500 : ℝ) := by ring
          have hnn : 0 ≤ (m : ℝ) ^ 4 + (4359 / 125 : ℝ) * m ^ 3 +
              (24469381 / 62500 : ℝ) * m ^ 2 + (45384287 / 31250 : ℝ) * m +
              (55671249 / 62500 : ℝ) := by positivity
          linarith
      have hsqrt_k : 4 * Real.sqrt 2 * (k : ℝ) * Real.sqrt ((k : ℝ) + 1) ≤
          (k : ℝ) ^ 2 + (7436 / 1000 : ℝ) * (k : ℝ) + 11104 / 1000 := by
        refine le_of_pow_le_pow_left₀ (by norm_num : 2 ≠ 0) (by positivity) ?_; rwa [hsq_eq]
      have hquad : e + 4 * Real.sqrt 2 * (k : ℝ) * Real.sqrt ((k : ℝ) + 1) ≤
          (e + (k + 1 : ℕ)) ^ 2 := by
        have hexp : (2718 / 1000 + (k : ℝ) + 1) ^ 2 ≤ (e + (k + 1 : ℕ)) ^ 2 := by
          push_cast; exact pow_le_pow_left₀ (by positivity) (by linarith) 2
        have hdiff : (2718 / 1000 + (k : ℝ) + 1) ^ 2 -
            (2719 / 1000 + ((k : ℝ) ^ 2 + (7436 / 1000 : ℝ) * (k : ℝ) + 11104 / 1000)) =
            524 / 1000000 := by ring
        linarith
      have hlogV : Real.log (e + 4 * Real.sqrt 2 * (k : ℝ) * Real.sqrt ((k : ℝ) + 1)) ≤
          2 * V := by
        have h := Real.log_le_log (by positivity) hquad; rwa [Real.log_pow, Nat.cast_ofNat] at h
      nlinarith
  · push Not at hx1
    have hs_prod : Real.sqrt (1 + x) * Real.sqrt (1 + (k : ℝ) * x) ≤
        Real.sqrt (k : ℝ) * (1 + x) :=
      calc Real.sqrt (1 + x) * Real.sqrt (1 + (k : ℝ) * x)
          ≤ Real.sqrt (1 + x) * Real.sqrt ((k : ℝ) * (1 + x)) :=
            mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by nlinarith)) (Real.sqrt_nonneg _)
        _ = Real.sqrt (k : ℝ) * (Real.sqrt (1 + x) * Real.sqrt (1 + x)) := by
            rw [Real.sqrt_mul (Nat.cast_nonneg k)]; ring
        _ = Real.sqrt (k : ℝ) * (1 + x) := by rw [Real.mul_self_sqrt (by linarith)]
    set A := 2 * (1 + Real.sqrt x) * (1 + x) * x; have hA_nn : 0 ≤ A := by positivity
    have harg_le : 1 + 2 * (1 + hG) * Real.sqrt (1 + x) * ((k : ℝ) * x) *
        Real.sqrt (1 + (k : ℝ) * x) ≤ (1 + A) * (k : ℝ) ^ (3 / 2 : ℝ) := by
      have hk_rpow : (k : ℝ) * Real.sqrt (k : ℝ) = (k : ℝ) ^ (3 / 2 : ℝ) := by
        rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add (by positivity),
          Real.rpow_one, Real.sqrt_eq_rpow]
      have hstep : 2 * (1 + hG) * Real.sqrt (1 + x) * ((k : ℝ) * x) *
          Real.sqrt (1 + (k : ℝ) * x) ≤ A * (k : ℝ) ^ (3 / 2 : ℝ) := by
        rw [(Real.sqrt_sq hhG).symm, ← hk_rpow]
        calc _ = (2 * (1 + Real.sqrt x) * x) * (k : ℝ) *
              (Real.sqrt (1 + x) * Real.sqrt (1 + (k : ℝ) * x)) := by ring
          _ ≤ (2 * (1 + Real.sqrt x) * x) * (k : ℝ) * (Real.sqrt (k : ℝ) * (1 + x)) :=
              mul_le_mul_of_nonneg_left hs_prod (by positivity)
          _ = A * ((k : ℝ) * Real.sqrt (k : ℝ)) := by simp only [A]; ring
      nlinarith [Real.one_le_rpow hk_real (by norm_num : (0 : ℝ) ≤ 3 / 2)]
    have hlog_split : Real.log (1 + 2 * (1 + hG) * Real.sqrt (1 + x) * ((k : ℝ) * x) *
        Real.sqrt (1 + (k : ℝ) * x)) ≤ Real.log (1 + A) + (3 / 2 : ℝ) * Real.log (k : ℝ) := by
      have h := Real.log_le_log harg_pos harg_le
      rwa [Real.log_mul (by positivity) (by positivity), Real.log_rpow (by positivity)] at h
    refine hlog_split.trans ?_
    by_cases hx2 : x ≤ 2
    · exact tangent_UV_amgm (a := 1) (b := 2) (sb := 142 / 100) (c0 := 20) (c1 := 55 / 10)
        (mp := 23) (dp := 10) (n := 12) (k0 := 5) zero_le_one (by norm_num) hx1.le hx2
        (by norm_num) (by norm_num) (by norm_num) hk (by norm_num) (by nlinarith) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num)
    · push Not at hx2
      by_cases hx38 : x ≤ 38 / 10
      · exact tangent_UV_amgm (a := 2) (b := 38 / 10) (sb := 195 / 100) (c0 := 56)
          (c1 := 119 / 10) (mp := 13) (dp := 5) (n := 5) (k0 := 4) zero_le_two (by norm_num)
          hx2.le hx38 (by norm_num) (by norm_num) (by norm_num) hk (by norm_num) (by nlinarith)
          (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (by norm_num) (by norm_num)
      · push Not at hx38
        by_cases hx6 : x ≤ 6
        · exact tangent_UV_amgm (a := 38 / 10) (b := 6) (sb := 245 / 100) (c0 := 157) (c1 := 24)
            (mp := 27) (dp := 10) (n := 9) (k0 := 3) (by norm_num) (by norm_num) hx38.le hx6
            (by norm_num) (by norm_num) (by norm_num) hk (by norm_num) (by nlinarith) (by norm_num)
            (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            (by norm_num)
        · push Not at hx6
          have h1A : 1 + A ≤ (Real.exp 1 + x) ^ ((2 * (30 : ℝ)) / (20 : ℝ)) := by
            have hsx : Real.sqrt x ≤ x / 4 + 1 :=
              Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith [sq_nonneg (x - 4)]⟩
            have hA1 : 1 + A ≤ 1 + 2 * (1 + (x / 4 + 1)) * (1 + x) * x := by
              have : 0 ≤ 2 * (1 + x) * x := by positivity
              dsimp only [A]; nlinarith
            set t := x - 6
            have hpoly : 1 + 2 * (1 + (x / 4 + 1)) * (1 + x) * x ≤ (2718 / 1000 + x) ^ 3 := by
              rw [show x = t + 6 by simp only [t]; ring]
              have hdiff : (2718 / 1000 + (t + 6)) ^ 3 -
                  (1 + 2 * (1 + ((t + 6) / 4 + 1)) * (1 + (t + 6)) * (t + 6)) =
                  (1 / 2 : ℝ) * t ^ 3 + (6327 / 500 : ℝ) * t ^ 2 +
                    (29002643 / 250000 : ℝ) * t + (45949840279 / 125000000 : ℝ) := by ring
              have hnn : 0 ≤ (1 / 2 : ℝ) * t ^ 3 + (6327 / 500 : ℝ) * t ^ 2 +
                  (29002643 / 250000 : ℝ) * t + (45949840279 / 125000000 : ℝ) := by
                have ht0 : 0 ≤ t := by linarith
                positivity
              linarith
            exact (hA1.trans (hpoly.trans (pow_le_pow_left₀ (by positivity)
              (by linarith : 2718 / 1000 + x ≤ e + x) 3))).trans_eq
              (by rw [show (2 * (30 : ℝ)) / (20 : ℝ) = (3 : ℕ) by norm_num, Real.rpow_natCast])
          exact combine_UV_amgm (m := 30) (n := 7) (den := 20) (x_min := 6) (k0 := 2)
            (by norm_num) hk hx_nn hx6.le (by norm_num) (by norm_num) hA_nn h1A (by norm_num)
            (by norm_num) (by norm_num)

end Papers.arxiv_2606_08783
