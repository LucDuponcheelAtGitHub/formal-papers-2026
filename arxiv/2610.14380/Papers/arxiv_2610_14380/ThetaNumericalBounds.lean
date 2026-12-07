module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Huck Bennett, Minki Hhan, Zihan Li, and
   Noah Stephens-Davidowitz, "Lattices with Large Kissing Number from Local Density",
   arXiv:2610.14380 (2026-10-09), https://arxiv.org/abs/2610.14380. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.InfiniteSum.NatInt

/-!
# Numerical Bounds for the $\mathbb{Z}^n$ Critical Exponent $p_0 \approx 2.1397$

This internal helper module establishes explicit rational bounds on $2^p$ and the shifted integer
Theta objective $e^{\tau / 2^p} \Theta_p(\mathbb{Z}, \tau)$ at $p_{\mathrm{lo}} = 2.13965$ and
$p_{\mathrm{hi}} = 2.13975$, certifying $2 < c_{p_{\mathrm{lo}}}$ and $c_{p_{\mathrm{hi}}} < 2$
and hence $2.13965 < p_0 < 2.13975$ (Theorem 2.10, part 3).
-/

public section

namespace Papers.arxiv_2610_14380

private noncomputable def expTaylor (n : ℕ) (x : ℝ) : ℝ :=
  ∑ m ∈ Finset.range n, x ^ m / (Nat.factorial m : ℝ)

private lemma abs_exp_sub_expTaylor12_le {x : ℝ} (hx : |x| ≤ 4 / 5) :
    |Real.exp x - expTaylor 12 x| ≤ 1 / 10 ^ 9 := by
  have hx1 : |x| ≤ 1 := hx.trans (by norm_num)
  have hb := Real.exp_bound hx1 (n := 12) (by norm_num)
  have hpow : |x| ^ 12 ≤ (4 / 5 : ℝ) ^ 12 := pow_le_pow_left₀ (abs_nonneg x) hx 12
  have hnum : (4 / 5 : ℝ) ^ 12 * ((13 : ℝ) / ((Nat.factorial 12 : ℝ) * 12)) ≤ 1 / 10 ^ 9 := by
    norm_num [Nat.factorial]
  have hden : (0 : ℝ) ≤ (13 : ℝ) / ((Nat.factorial 12 : ℝ) * 12) := by positivity
  have hcast : ((Nat.succ 12 : ℕ) : ℝ) = (13 : ℝ) := by norm_num
  rw [hcast] at hb
  exact hb.trans ((mul_le_mul_of_nonneg_right hpow hden).trans hnum)

private lemma exp_bounds_of_le {a b : ℝ} (ha : -(4 / 5) ≤ a) (hb : b ≤ 4 / 5) {x : ℝ}
    (hax : a ≤ x) (hxb : x ≤ b) :
    expTaylor 12 a - 1 / 10 ^ 9 ≤ Real.exp x ∧ Real.exp x ≤ expTaylor 12 b + 1 / 10 ^ 9 := by
  have hab : a ≤ b := hax.trans hxb
  have ha_abs : |a| ≤ 4 / 5 := abs_le.mpr ⟨ha, hab.trans hb⟩
  have hb_abs : |b| ≤ 4 / 5 := abs_le.mpr ⟨ha.trans hab, hb⟩
  have hta := (abs_sub_le_iff.mp (abs_exp_sub_expTaylor12_le ha_abs)).2
  have htb := (abs_sub_le_iff.mp (abs_exp_sub_expTaylor12_le hb_abs)).1
  exact ⟨by linarith [Real.exp_le_exp.mpr hax], by linarith [Real.exp_le_exp.mpr hxb]⟩

private lemma exp_bounds_num {a b : ℝ} (ha : -(4 / 5) ≤ a) (hb : b ≤ 4 / 5) {x : ℝ}
    (hax : a ≤ x) (hxb : x ≤ b)
    {L U : ℝ} (hL : L ≤ expTaylor 12 a - 1 / 10 ^ 9)
    (hU : expTaylor 12 b + 1 / 10 ^ 9 ≤ U) :
    L ≤ Real.exp x ∧ Real.exp x ≤ U := by
  have he := exp_bounds_of_le ha hb hax hxb
  exact ⟨hL.trans he.1, he.2.trans hU⟩

private lemma exp_two_mul_bounds {a b : ℝ} (ha : -(4 / 5) ≤ a) (hb : b ≤ 4 / 5) {x : ℝ}
    (hax : 2 * a ≤ x) (hxb : x ≤ 2 * b)
    {L U : ℝ} (hL0 : 0 ≤ L) (hL : L ≤ expTaylor 12 a - 1 / 10 ^ 9)
    (hU : expTaylor 12 b + 1 / 10 ^ 9 ≤ U) :
    L ^ 2 ≤ Real.exp x ∧ Real.exp x ≤ U ^ 2 := by
  have hhalf := exp_bounds_of_le ha hb (by linarith : a ≤ x / 2) (by linarith : x / 2 ≤ b)
  have hexp : Real.exp x = (Real.exp (x / 2)) ^ 2 := by
    rw [← Real.exp_nat_mul]; congr 1; ring
  rw [hexp]
  exact ⟨pow_le_pow_left₀ hL0 (hL.trans hhalf.1) 2,
    pow_le_pow_left₀ (Real.exp_pos _).le (hhalf.2.trans hU) 2⟩

private lemma exp_sixteen_mul_bounds {a b : ℝ} (ha : -(4 / 5) ≤ a) (hb : b ≤ 4 / 5) {x : ℝ}
    (hax : 16 * a ≤ x) (hxb : x ≤ 16 * b)
    {L U : ℝ} (hL0 : 0 ≤ L) (hL : L ≤ expTaylor 12 a - 1 / 10 ^ 9)
    (hU : expTaylor 12 b + 1 / 10 ^ 9 ≤ U) :
    L ^ 16 ≤ Real.exp x ∧ Real.exp x ≤ U ^ 16 := by
  have h16 := exp_bounds_of_le ha hb (by linarith : a ≤ x / 16) (by linarith : x / 16 ≤ b)
  have hexp : Real.exp x = (Real.exp (x / 16)) ^ 16 := by
    rw [← Real.exp_nat_mul]; congr 1; ring
  rw [hexp]
  exact ⟨pow_le_pow_left₀ hL0 (hL.trans h16.1) 16,
    pow_le_pow_left₀ (Real.exp_pos _).le (h16.2.trans hU) 16⟩

private lemma two_rpow_pLo_bounds :
    (4.40655128 : ℝ) ≤ (2 : ℝ) ^ (2.13965 : ℝ) ∧ (2 : ℝ) ^ (2.13965 : ℝ) ≤ 4.40655131 := by
  rw [Real.rpow_def_of_pos two_pos]
  have hlog_lo := Real.log_two_gt_d9
  have hlog_hi := Real.log_two_lt_d9
  have h := exp_two_mul_bounds (a := 0.741546182) (b := 0.741546183) (by norm_num) (by norm_num)
    (x := Real.log 2 * 2.13965) (by linarith) (by linarith)
    (L := 2.099178717) (U := 2.099178722) (by norm_num)
    (by norm_num [expTaylor, Finset.sum_range_succ, Nat.factorial])
    (by norm_num [expTaylor, Finset.sum_range_succ, Nat.factorial])
  exact ⟨by linarith [show (4.40655128 : ℝ) ≤ 2.099178717 ^ 2 by norm_num],
    by linarith [show (2.099178722 : ℝ) ^ 2 ≤ 4.40655131 by norm_num]⟩

private lemma two_rpow_pHi_bounds :
    (4.40685674 : ℝ) ≤ (2 : ℝ) ^ (2.13975 : ℝ) ∧ (2 : ℝ) ^ (2.13975 : ℝ) ≤ 4.40685676 := by
  rw [Real.rpow_def_of_pos two_pos]
  have hlog_lo := Real.log_two_gt_d9
  have hlog_hi := Real.log_two_lt_d9
  have h := exp_two_mul_bounds (a := 0.7415808395) (b := 0.7415808401) (by norm_num) (by norm_num)
    (x := Real.log 2 * 2.13975) (by linarith) (by linarith)
    (L := 2.09925147139) (U := 2.099251475) (by norm_num)
    (by norm_num [expTaylor, Finset.sum_range_succ, Nat.factorial])
    (by norm_num [expTaylor, Finset.sum_range_succ, Nat.factorial])
  exact ⟨by linarith [show (4.40685674 : ℝ) ≤ 2.09925147139 ^ 2 by norm_num],
    by linarith [show (2.099251475 : ℝ) ^ 2 ≤ 4.40685676 by norm_num]⟩

private lemma inv_bounds_of_pos {x lo hi a b : ℝ} (hlo : 0 < lo)
    (h1 : lo ≤ x) (h2 : x ≤ hi) (ha : a ≤ 1 / hi) (hb : 1 / lo ≤ b) :
    a ≤ 1 / x ∧ 1 / x ≤ b := by
  have hx : 0 < x := lt_of_lt_of_le hlo h1
  exact ⟨ha.trans (one_div_le_one_div_of_le hx h2),
    (one_div_le_one_div_of_le hlo h1).trans hb⟩

private lemma exp_convex_tangent (c τ₀ τ : ℝ) :
    Real.exp (c * τ₀) * (1 + c * (τ - τ₀)) ≤ Real.exp (c * τ) := by
  have h := Real.add_one_le_exp (c * (τ - τ₀))
  have hm := mul_le_mul_of_nonneg_left h (Real.exp_pos (c * τ₀)).le
  calc Real.exp (c * τ₀) * (1 + c * (τ - τ₀))
      = Real.exp (c * τ₀) * (c * (τ - τ₀) + 1) := by ring
    _ ≤ Real.exp (c * τ₀) * Real.exp (c * (τ - τ₀)) := hm
    _ = Real.exp (c * τ) := by rw [← Real.exp_add]; congr 1; ring

private lemma pLo_c0_bounds :
    (0.226934836 : ℝ) ≤ 1 / (2 : ℝ) ^ (2.13965 : ℝ) ∧
      1 / (2 : ℝ) ^ (2.13965 : ℝ) ≤ 0.226934839 := by
  obtain ⟨r2_lo, r2_hi⟩ := two_rpow_pLo_bounds
  exact inv_bounds_of_pos (by norm_num) r2_lo r2_hi (by norm_num) (by norm_num)

private lemma pLo_c1_bounds :
    (-0.773065164 : ℝ) ≤ 1 / (2 : ℝ) ^ (2.13965 : ℝ) - 1 ∧
      1 / (2 : ℝ) ^ (2.13965 : ℝ) - 1 ≤ -0.773065161 := by
  obtain ⟨h0, h1⟩ := pLo_c0_bounds
  exact ⟨by linarith, by linarith⟩

private lemma pLo_c2_bounds :
    (-4.179616474 : ℝ) ≤ 1 / (2 : ℝ) ^ (2.13965 : ℝ) - (2 : ℝ) ^ (2.13965 : ℝ) ∧
      1 / (2 : ℝ) ^ (2.13965 : ℝ) - (2 : ℝ) ^ (2.13965 : ℝ) ≤ -4.179616441 := by
  obtain ⟨h0, h1⟩ := pLo_c0_bounds
  obtain ⟨r0, r1⟩ := two_rpow_pLo_bounds
  exact ⟨by linarith, by linarith⟩

private lemma pLo_tau1_exp_bounds :
    ((1.54817449 : ℝ) ≤ Real.exp ((1 / (2 : ℝ) ^ (2.13965 : ℝ)) * 1.926) ∧
      Real.exp ((1 / (2 : ℝ) ^ (2.13965 : ℝ)) * 1.926) ≤ 1.54817452) ∧
    ((0.22561535 : ℝ) ≤ Real.exp ((1 / (2 : ℝ) ^ (2.13965 : ℝ) - 1) * 1.926) ∧
      Real.exp ((1 / (2 : ℝ) ^ (2.13965 : ℝ) - 1) * 1.926) ≤ 0.22561543) ∧
    ((0.00031912 : ℝ) ≤
        Real.exp ((1 / (2 : ℝ) ^ (2.13965 : ℝ) - (2 : ℝ) ^ (2.13965 : ℝ)) * 1.926) ∧
      Real.exp ((1 / (2 : ℝ) ^ (2.13965 : ℝ) - (2 : ℝ) ^ (2.13965 : ℝ)) * 1.926) ≤ 0.00031913) := by
  obtain ⟨hc0_lo, hc0_hi⟩ := pLo_c0_bounds
  obtain ⟨hc1_lo, hc1_hi⟩ := pLo_c1_bounds
  obtain ⟨hc2_lo, hc2_hi⟩ := pLo_c2_bounds
  refine ⟨?_, ?_, ?_⟩
  · exact exp_bounds_num (a := 0.43707649) (b := 0.43707650) (by norm_num) (by norm_num)
      (by linarith) (by linarith)
      (by norm_num [expTaylor, Finset.sum_range_succ, Nat.factorial])
      (by norm_num [expTaylor, Finset.sum_range_succ, Nat.factorial])
  · have h := exp_two_mul_bounds (a := -0.7444618) (b := -0.7444617) (by norm_num) (by norm_num)
      (x := (1 / (2 : ℝ) ^ (2.13965 : ℝ) - 1) * 1.926) (by linarith) (by linarith)
      (L := 0.47498985) (U := 0.47498992) (by norm_num)
      (by norm_num [expTaylor, Finset.sum_range_succ, Nat.factorial])
      (by norm_num [expTaylor, Finset.sum_range_succ, Nat.factorial])
    exact ⟨by linarith [show (0.22561535 : ℝ) ≤ 0.47498985 ^ 2 by norm_num],
      by linarith [show (0.47498992 : ℝ) ^ 2 ≤ 0.22561543 by norm_num]⟩
  · have h := exp_sixteen_mul_bounds (a := -0.5031214) (b := -0.5031213)
      (by norm_num) (by norm_num)
      (x := (1 / (2 : ℝ) ^ (2.13965 : ℝ) - (2 : ℝ) ^ (2.13965 : ℝ)) * 1.926)
      (by linarith) (by linarith)
      (L := 0.60464038) (U := 0.60464047) (by norm_num)
      (by norm_num [expTaylor, Finset.sum_range_succ, Nat.factorial])
      (by norm_num [expTaylor, Finset.sum_range_succ, Nat.factorial])
    exact ⟨by linarith [show (0.00031912 : ℝ) ≤ 0.60464038 ^ 16 by norm_num],
      by linarith [show (0.60464047 : ℝ) ^ 16 ≤ 0.00031913 by norm_num]⟩

private lemma pLo_tau2_exp_bounds :
    ((1.54852585 : ℝ) ≤ Real.exp ((1 / (2 : ℝ) ^ (2.13965 : ℝ)) * 1.927) ∧
      Real.exp ((1 / (2 : ℝ) ^ (2.13965 : ℝ)) * 1.927) ≤ 1.54852590) ∧
    ((0.22544102 : ℝ) ≤ Real.exp ((1 / (2 : ℝ) ^ (2.13965 : ℝ) - 1) * 1.927) ∧
      Real.exp ((1 / (2 : ℝ) ^ (2.13965 : ℝ) - 1) * 1.927) ≤ 0.22544108) ∧
    ((0.00031778 : ℝ) ≤
        Real.exp ((1 / (2 : ℝ) ^ (2.13965 : ℝ) - (2 : ℝ) ^ (2.13965 : ℝ)) * 1.927) ∧
      Real.exp ((1 / (2 : ℝ) ^ (2.13965 : ℝ) - (2 : ℝ) ^ (2.13965 : ℝ)) * 1.927) ≤ 0.00031780) := by
  obtain ⟨hc0_lo, hc0_hi⟩ := pLo_c0_bounds
  obtain ⟨hc1_lo, hc1_hi⟩ := pLo_c1_bounds
  obtain ⟨hc2_lo, hc2_hi⟩ := pLo_c2_bounds
  refine ⟨?_, ?_, ?_⟩
  · exact exp_bounds_num (a := 0.43730342) (b := 0.43730344) (by norm_num) (by norm_num)
      (by linarith) (by linarith)
      (by norm_num [expTaylor, Finset.sum_range_succ, Nat.factorial])
      (by norm_num [expTaylor, Finset.sum_range_succ, Nat.factorial])
  · have h := exp_two_mul_bounds (a := -0.7448483) (b := -0.74484828) (by norm_num) (by norm_num)
      (x := (1 / (2 : ℝ) ^ (2.13965 : ℝ) - 1) * 1.927) (by linarith) (by linarith)
      (L := 0.47480630) (U := 0.47480636) (by norm_num)
      (by norm_num [expTaylor, Finset.sum_range_succ, Nat.factorial])
      (by norm_num [expTaylor, Finset.sum_range_succ, Nat.factorial])
    exact ⟨by linarith [show (0.22544102 : ℝ) ≤ 0.47480630 ^ 2 by norm_num],
      by linarith [show (0.47480636 : ℝ) ^ 2 ≤ 0.22544108 by norm_num]⟩
  · have h := exp_sixteen_mul_bounds (a := -0.5033826) (b := -0.5033825)
      (by norm_num) (by norm_num)
      (x := (1 / (2 : ℝ) ^ (2.13965 : ℝ) - (2 : ℝ) ^ (2.13965 : ℝ)) * 1.927)
      (by linarith) (by linarith)
      (L := 0.60448245) (U := 0.60448254) (by norm_num)
      (by norm_num [expTaylor, Finset.sum_range_succ, Nat.factorial])
      (by norm_num [expTaylor, Finset.sum_range_succ, Nat.factorial])
    exact ⟨by linarith [show (0.00031778 : ℝ) ≤ 0.60448245 ^ 16 by norm_num],
      by linarith [show (0.60448254 : ℝ) ^ 16 ≤ 0.00031780 by norm_num]⟩

private lemma pLo_tau1_summary :
    let c0 := 1 / (2 : ℝ) ^ (2.13965 : ℝ)
    let c1 := c0 - 1
    let c2 := c0 - (2 : ℝ) ^ (2.13965 : ℝ)
    (2.0000434 : ℝ) ≤ Real.exp (c0 * 1.926) + 2 * Real.exp (c1 * 1.926) +
        2 * Real.exp (c2 * 1.926) ∧
      (-0.00017 : ℝ) ≤ c0 * Real.exp (c0 * 1.926) + 2 * c1 * Real.exp (c1 * 1.926) +
        2 * c2 * Real.exp (c2 * 1.926) ∧
      c0 * Real.exp (c0 * 1.926) + 2 * c1 * Real.exp (c1 * 1.926) +
        2 * c2 * Real.exp (c2 * 1.926) ≤ 0 := by
  obtain ⟨hc0_lo, hc0_hi⟩ := pLo_c0_bounds
  obtain ⟨hc1_lo, hc1_hi⟩ := pLo_c1_bounds
  obtain ⟨hc2_lo, hc2_hi⟩ := pLo_c2_bounds
  obtain ⟨he0, he1, he2⟩ := pLo_tau1_exp_bounds
  refine ⟨by linarith [he0.1, he1.1, he2.1], ?_, ?_⟩
  · have t0 := mul_le_mul hc0_lo he0.1 (by norm_num) (by linarith)
    have t1 : (-0.773065164 : ℝ) * 0.22561543 ≤
        (1 / (2 : ℝ) ^ (2.13965 : ℝ) - 1) * Real.exp ((1 / (2 : ℝ) ^ (2.13965 : ℝ) - 1) * 1.926) :=
      calc (-0.773065164 : ℝ) * 0.22561543
          ≤ (1 / (2 : ℝ) ^ (2.13965 : ℝ) - 1) * 0.22561543 :=
            mul_le_mul_of_nonneg_right hc1_lo (by norm_num)
        _ ≤ _ := mul_le_mul_of_nonpos_left he1.2 (by linarith)
    have t2 : (-4.179616474 : ℝ) * 0.00031913 ≤
        (1 / (2 : ℝ) ^ (2.13965 : ℝ) - (2 : ℝ) ^ (2.13965 : ℝ)) *
          Real.exp ((1 / (2 : ℝ) ^ (2.13965 : ℝ) - (2 : ℝ) ^ (2.13965 : ℝ)) * 1.926) :=
      calc (-4.179616474 : ℝ) * 0.00031913
          ≤ (1 / (2 : ℝ) ^ (2.13965 : ℝ) - (2 : ℝ) ^ (2.13965 : ℝ)) * 0.00031913 :=
            mul_le_mul_of_nonneg_right hc2_lo (by norm_num)
        _ ≤ _ := mul_le_mul_of_nonpos_left he2.2 (by linarith)
    linarith [t0, t1, t2]
  · have t0 := mul_le_mul hc0_hi he0.2 (Real.exp_pos _).le (by norm_num)
    have t1 : (1 / (2 : ℝ) ^ (2.13965 : ℝ) - 1) *
          Real.exp ((1 / (2 : ℝ) ^ (2.13965 : ℝ) - 1) * 1.926) ≤
        (-0.773065161 : ℝ) * 0.22561535 :=
      calc (1 / (2 : ℝ) ^ (2.13965 : ℝ) - 1) *
            Real.exp ((1 / (2 : ℝ) ^ (2.13965 : ℝ) - 1) * 1.926)
          ≤ (1 / (2 : ℝ) ^ (2.13965 : ℝ) - 1) * 0.22561535 :=
            mul_le_mul_of_nonpos_left he1.1 (by linarith)
        _ ≤ (-0.773065161 : ℝ) * 0.22561535 :=
            mul_le_mul_of_nonneg_right hc1_hi (by norm_num)
    have t2 : (1 / (2 : ℝ) ^ (2.13965 : ℝ) - (2 : ℝ) ^ (2.13965 : ℝ)) *
          Real.exp ((1 / (2 : ℝ) ^ (2.13965 : ℝ) - (2 : ℝ) ^ (2.13965 : ℝ)) * 1.926) ≤
        (-4.179616441 : ℝ) * 0.00031912 :=
      calc (1 / (2 : ℝ) ^ (2.13965 : ℝ) - (2 : ℝ) ^ (2.13965 : ℝ)) *
            Real.exp ((1 / (2 : ℝ) ^ (2.13965 : ℝ) - (2 : ℝ) ^ (2.13965 : ℝ)) * 1.926)
          ≤ (1 / (2 : ℝ) ^ (2.13965 : ℝ) - (2 : ℝ) ^ (2.13965 : ℝ)) * 0.00031912 :=
            mul_le_mul_of_nonpos_left he2.1 (by linarith)
        _ ≤ (-4.179616441 : ℝ) * 0.00031912 :=
            mul_le_mul_of_nonneg_right hc2_hi (by norm_num)
    linarith [t0, t1, t2]

private lemma pLo_tau2_summary :
    let c0 := 1 / (2 : ℝ) ^ (2.13965 : ℝ)
    let c1 := c0 - 1
    let c2 := c0 - (2 : ℝ) ^ (2.13965 : ℝ)
    (2.0000434 : ℝ) ≤ Real.exp (c0 * 1.927) + 2 * Real.exp (c1 * 1.927) +
        2 * Real.exp (c2 * 1.927) ∧
      0 ≤ c0 * Real.exp (c0 * 1.927) + 2 * c1 * Real.exp (c1 * 1.927) +
        2 * c2 * Real.exp (c2 * 1.927) := by
  obtain ⟨hc0_lo, _⟩ := pLo_c0_bounds
  obtain ⟨hc1_lo, _⟩ := pLo_c1_bounds
  obtain ⟨hc2_lo, _⟩ := pLo_c2_bounds
  obtain ⟨he0, he1, he2⟩ := pLo_tau2_exp_bounds
  refine ⟨by linarith [he0.1, he1.1, he2.1], ?_⟩
  have t0 := mul_le_mul hc0_lo he0.1 (by norm_num) (by linarith)
  have t1 : (-0.773065164 : ℝ) * 0.22544108 ≤
      (1 / (2 : ℝ) ^ (2.13965 : ℝ) - 1) * Real.exp ((1 / (2 : ℝ) ^ (2.13965 : ℝ) - 1) * 1.927) :=
    calc (-0.773065164 : ℝ) * 0.22544108
        ≤ (1 / (2 : ℝ) ^ (2.13965 : ℝ) - 1) * 0.22544108 :=
          mul_le_mul_of_nonneg_right hc1_lo (by norm_num)
      _ ≤ _ := mul_le_mul_of_nonpos_left he1.2 (by linarith)
  have t2 : (-4.179616474 : ℝ) * 0.00031780 ≤
      (1 / (2 : ℝ) ^ (2.13965 : ℝ) - (2 : ℝ) ^ (2.13965 : ℝ)) *
        Real.exp ((1 / (2 : ℝ) ^ (2.13965 : ℝ) - (2 : ℝ) ^ (2.13965 : ℝ)) * 1.927) :=
    calc (-4.179616474 : ℝ) * 0.00031780
        ≤ (1 / (2 : ℝ) ^ (2.13965 : ℝ) - (2 : ℝ) ^ (2.13965 : ℝ)) * 0.00031780 :=
          mul_le_mul_of_nonneg_right hc2_lo (by norm_num)
      _ ≤ _ := mul_le_mul_of_nonpos_left he2.2 (by linarith)
  linarith [t0, t1, t2]

/-- Strict lower bound `2 < S(2.13965, τ)` for all `τ : ℝ`, where
`S(p, τ) = exp(τ / 2^p) + 2 * exp(τ * (1 / 2^p - 1)) + 2 * exp(τ * (1 / 2^p - 2^p))`. -/
theorem two_lt_truncShiftedTheta_pLo (τ : ℝ) :
    (2 : ℝ) <
      Real.exp (τ * (1 / (2 : ℝ) ^ (2.13965 : ℝ))) +
        2 * Real.exp (τ * (1 / (2 : ℝ) ^ (2.13965 : ℝ) - 1)) +
        2 * Real.exp (τ * (1 / (2 : ℝ) ^ (2.13965 : ℝ) - (2 : ℝ) ^ (2.13965 : ℝ))) := by
  have tan_sum : ∀ τ₀ : ℝ,
      (Real.exp ((1 / (2 : ℝ) ^ (2.13965 : ℝ)) * τ₀) +
          2 * Real.exp ((1 / (2 : ℝ) ^ (2.13965 : ℝ) - 1) * τ₀) +
          2 * Real.exp ((1 / (2 : ℝ) ^ (2.13965 : ℝ) - (2 : ℝ) ^ (2.13965 : ℝ)) * τ₀)) +
        ((1 / (2 : ℝ) ^ (2.13965 : ℝ)) * Real.exp ((1 / (2 : ℝ) ^ (2.13965 : ℝ)) * τ₀) +
          2 * (1 / (2 : ℝ) ^ (2.13965 : ℝ) - 1) *
            Real.exp ((1 / (2 : ℝ) ^ (2.13965 : ℝ) - 1) * τ₀) +
          2 * (1 / (2 : ℝ) ^ (2.13965 : ℝ) - (2 : ℝ) ^ (2.13965 : ℝ)) *
            Real.exp ((1 / (2 : ℝ) ^ (2.13965 : ℝ) - (2 : ℝ) ^ (2.13965 : ℝ)) * τ₀)) *
          (τ - τ₀) ≤
        Real.exp (τ * (1 / (2 : ℝ) ^ (2.13965 : ℝ))) +
          2 * Real.exp (τ * (1 / (2 : ℝ) ^ (2.13965 : ℝ) - 1)) +
          2 * Real.exp (τ * (1 / (2 : ℝ) ^ (2.13965 : ℝ) - (2 : ℝ) ^ (2.13965 : ℝ))) := by
    intro τ₀
    have t0 := exp_convex_tangent (1 / (2 : ℝ) ^ (2.13965 : ℝ)) τ₀ τ
    have t1 := exp_convex_tangent (1 / (2 : ℝ) ^ (2.13965 : ℝ) - 1) τ₀ τ
    have t2 := exp_convex_tangent (1 / (2 : ℝ) ^ (2.13965 : ℝ) - (2 : ℝ) ^ (2.13965 : ℝ)) τ₀ τ
    rw [mul_comm _ τ] at t0 t1 t2
    linarith [t0, t1, t2]
  obtain ⟨hS1, hD1_lo, hD1_hi⟩ := pLo_tau1_summary
  by_cases hτ1 : τ ≤ 1.926
  · have hmul : 0 ≤ ((1 / (2 : ℝ) ^ (2.13965 : ℝ)) *
          Real.exp ((1 / (2 : ℝ) ^ (2.13965 : ℝ)) * 1.926) +
        2 * (1 / (2 : ℝ) ^ (2.13965 : ℝ) - 1) *
          Real.exp ((1 / (2 : ℝ) ^ (2.13965 : ℝ) - 1) * 1.926) +
        2 * (1 / (2 : ℝ) ^ (2.13965 : ℝ) - (2 : ℝ) ^ (2.13965 : ℝ)) *
          Real.exp ((1 / (2 : ℝ) ^ (2.13965 : ℝ) - (2 : ℝ) ^ (2.13965 : ℝ)) * 1.926)) *
        (τ - 1.926) :=
      mul_nonneg_of_nonpos_of_nonpos hD1_hi (sub_nonpos.mpr hτ1)
    linarith only [hS1, hmul, tan_sum 1.926]
  · by_cases hτ2 : τ ≤ 1.927
    · have h1 : 0 ≤ τ - 1.926 := by linarith
      have h2 : τ - 1.926 ≤ 1.927 - 1.926 := by linarith
      have hmul1 : (-0.00017 : ℝ) * (1.927 - 1.926) ≤ (-0.00017 : ℝ) * (τ - 1.926) :=
        mul_le_mul_of_nonpos_left h2 (by norm_num)
      have hmul2 : (-0.00017 : ℝ) * (τ - 1.926) ≤
          ((1 / (2 : ℝ) ^ (2.13965 : ℝ)) * Real.exp ((1 / (2 : ℝ) ^ (2.13965 : ℝ)) * 1.926) +
            2 * (1 / (2 : ℝ) ^ (2.13965 : ℝ) - 1) *
              Real.exp ((1 / (2 : ℝ) ^ (2.13965 : ℝ) - 1) * 1.926) +
            2 * (1 / (2 : ℝ) ^ (2.13965 : ℝ) - (2 : ℝ) ^ (2.13965 : ℝ)) *
              Real.exp ((1 / (2 : ℝ) ^ (2.13965 : ℝ) - (2 : ℝ) ^ (2.13965 : ℝ)) * 1.926)) *
            (τ - 1.926) :=
        mul_le_mul_of_nonneg_right hD1_lo h1
      linarith only [hS1, hmul1, hmul2, tan_sum 1.926]
    · obtain ⟨hS2, hD2⟩ := pLo_tau2_summary
      have hmul : 0 ≤ ((1 / (2 : ℝ) ^ (2.13965 : ℝ)) *
            Real.exp ((1 / (2 : ℝ) ^ (2.13965 : ℝ)) * 1.927) +
          2 * (1 / (2 : ℝ) ^ (2.13965 : ℝ) - 1) *
            Real.exp ((1 / (2 : ℝ) ^ (2.13965 : ℝ) - 1) * 1.927) +
          2 * (1 / (2 : ℝ) ^ (2.13965 : ℝ) - (2 : ℝ) ^ (2.13965 : ℝ)) *
            Real.exp ((1 / (2 : ℝ) ^ (2.13965 : ℝ) - (2 : ℝ) ^ (2.13965 : ℝ)) * 1.927)) *
          (τ - 1.927) :=
        mul_nonneg hD2 (by linarith)
      linarith only [hS2, hmul, tan_sum 1.927]

/-- Strict upper bound at `p = 2.13975` and `τ = 1.9265` on the truncated sum plus geometric
tail, certifying `intShiftedTheta 2.13975 1.9265 < 2`. -/
theorem truncShiftedTheta_pHi_add_tail_lt_two :
    Real.exp ((1.9265 : ℝ) / (2 : ℝ) ^ (2.13975 : ℝ)) *
        (1 + 2 * Real.exp (-1.9265) + 2 * Real.exp (-1.9265 * (2 : ℝ) ^ (2.13975 : ℝ)) +
          2 * Real.exp (-1.9265 * (9 : ℝ)) / (1 - Real.exp (-1.9265))) < 2 := by
  obtain ⟨r2_lo, r2_hi⟩ := two_rpow_pHi_bounds
  have hc0 : (0.226919106 : ℝ) ≤ 1 / (2 : ℝ) ^ (2.13975 : ℝ) ∧
      1 / (2 : ℝ) ^ (2.13975 : ℝ) ≤ 0.226919109 :=
    inv_bounds_of_pos (by norm_num) r2_lo r2_hi (by norm_num) (by norm_num)
  have hdiv_eq : (1.9265 : ℝ) / (2 : ℝ) ^ (2.13975 : ℝ) =
      1.9265 * (1 / (2 : ℝ) ^ (2.13975 : ℝ)) := by ring
  have he_pre := exp_bounds_num (a := 0.43715965) (b := 0.43715967) (by norm_num) (by norm_num)
    (x := (1.9265 : ℝ) / (2 : ℝ) ^ (2.13975 : ℝ))
    (by rw [hdiv_eq]; nlinarith [hc0.1])
    (by rw [hdiv_eq]; nlinarith [hc0.2])
    (L := 1.54830320) (U := 1.54830328)
    (by norm_num [expTaylor, Finset.sum_range_succ, Nat.factorial])
    (by norm_num [expTaylor, Finset.sum_range_succ, Nat.factorial])
  have he_pre_hi : Real.exp ((1.9265 : ℝ) / (2 : ℝ) ^ (2.13975 : ℝ)) ≤ 1.54830328 := he_pre.2
  have he1 := exp_sixteen_mul_bounds (a := -0.120407) (b := -0.120406)
    (by norm_num) (by norm_num) (x := (-1.9265 : ℝ)) (by norm_num) (by norm_num)
    (L := 0.886559) (U := 0.886561) (by norm_num)
    (by norm_num [expTaylor, Finset.sum_range_succ, Nat.factorial])
    (by norm_num [expTaylor, Finset.sum_range_succ, Nat.factorial])
  have he1_hi : Real.exp (-1.9265 : ℝ) ≤ 0.145660 := by
    linarith [show (0.886561 : ℝ) ^ 16 ≤ 0.145660 by norm_num]
  have he2 := exp_sixteen_mul_bounds (a := -0.530614) (b := -0.530612)
    (by norm_num) (by norm_num)
    (x := -1.9265 * (2 : ℝ) ^ (2.13975 : ℝ)) (by linarith) (by linarith)
    (L := 0.588240) (U := 0.588246) (by norm_num)
    (by norm_num [expTaylor, Finset.sum_range_succ, Nat.factorial])
    (by norm_num [expTaylor, Finset.sum_range_succ, Nat.factorial])
  have he2_hi : Real.exp (-1.9265 * (2 : ℝ) ^ (2.13975 : ℝ)) ≤ 0.00020562 := by
    linarith [show (0.588246 : ℝ) ^ 16 ≤ 0.00020562 by norm_num]
  have he9 : Real.exp (-1.9265 * (9 : ℝ)) ≤ 1 / 10 ^ 7 := by
    have hle : (-1.9265 * (9 : ℝ)) ≤ -17 := by norm_num
    have h1 : Real.exp (-17 : ℝ) = (Real.exp (-1 : ℝ)) ^ 17 := by
      rw [← Real.exp_nat_mul]; norm_num
    have h2 : Real.exp (-1 : ℝ) < 0.36788 := lt_trans Real.exp_neg_one_lt_d9 (by norm_num)
    have h3 : (Real.exp (-1 : ℝ)) ^ 17 ≤ (0.36788 : ℝ) ^ 17 :=
      pow_le_pow_left₀ (Real.exp_pos _).le h2.le 17
    have h4 : (0.36788 : ℝ) ^ 17 ≤ 1 / 10 ^ 7 := by norm_num
    exact (Real.exp_le_exp.mpr hle).trans (by rw [h1]; exact h3.trans h4)
  have hden_pos : 0 < 1 - Real.exp (-1.9265 : ℝ) := by linarith
  have htail : 2 * Real.exp (-1.9265 * (9 : ℝ)) / (1 - Real.exp (-1.9265)) ≤ 1 / 10 ^ 6 := by
    rw [div_le_iff₀ hden_pos]
    nlinarith
  have hsum :
      1 + 2 * Real.exp (-1.9265) + 2 * Real.exp (-1.9265 * (2 : ℝ) ^ (2.13975 : ℝ)) +
        2 * Real.exp (-1.9265 * (9 : ℝ)) / (1 - Real.exp (-1.9265)) ≤ 1.291733 := by
    linarith
  have hsum_nn :
      0 ≤ 1 + 2 * Real.exp (-1.9265) + 2 * Real.exp (-1.9265 * (2 : ℝ) ^ (2.13975 : ℝ)) +
        2 * Real.exp (-1.9265 * (9 : ℝ)) / (1 - Real.exp (-1.9265)) := by
    have h9pos : 0 ≤ Real.exp (-1.9265 * (9 : ℝ)) := (Real.exp_pos _).le
    have hdiv : 0 ≤ 2 * Real.exp (-1.9265 * (9 : ℝ)) / (1 - Real.exp (-1.9265)) :=
      div_nonneg (by positivity) hden_pos.le
    linarith [Real.exp_pos (-1.9265 : ℝ), Real.exp_pos (-1.9265 * (2 : ℝ) ^ (2.13975 : ℝ))]
  have hprod :
      Real.exp ((1.9265 : ℝ) / (2 : ℝ) ^ (2.13975 : ℝ)) *
        (1 + 2 * Real.exp (-1.9265) + 2 * Real.exp (-1.9265 * (2 : ℝ) ^ (2.13975 : ℝ)) +
          2 * Real.exp (-1.9265 * (9 : ℝ)) / (1 - Real.exp (-1.9265))) ≤
        1.54830328 * 1.291733 :=
    mul_le_mul he_pre_hi hsum hsum_nn (by norm_num)
  linarith [show (1.54830328 * 1.291733 : ℝ) < 2 by norm_num]

/-- Full shifted series lower bound at `p = 2.13965` for every `τ : ℝ` with summable positive-index
terms. -/
theorem two_lt_shiftedSeries_pLo {τ : ℝ}
    (hs : Summable fun n : ℕ ↦ Real.exp (-τ * ((n + 1 : ℕ) : ℝ) ^ (2.13965 : ℝ))) :
    (2 : ℝ) < Real.exp (τ / (2 : ℝ) ^ (2.13965 : ℝ)) *
      (1 + 2 * ∑' n : ℕ, Real.exp (-τ * ((n + 1 : ℕ) : ℝ) ^ (2.13965 : ℝ))) := by
  have htrunc : Real.exp (-τ) + Real.exp (-τ * (2 : ℝ) ^ (2.13965 : ℝ)) ≤
      ∑' n : ℕ, Real.exp (-τ * ((n + 1 : ℕ) : ℝ) ^ (2.13965 : ℝ)) := by
    have h01 := hs.sum_le_tsum ({0, 1} : Finset ℕ) fun _ _ ↦ (Real.exp_pos _).le
    rw [Finset.sum_pair (by norm_num : (0 : ℕ) ≠ 1)] at h01
    simpa [Nat.cast_one, Real.one_rpow, mul_one] using h01
  have h0 : Real.exp (τ / (2 : ℝ) ^ (2.13965 : ℝ)) =
      Real.exp (τ * (1 / (2 : ℝ) ^ (2.13965 : ℝ))) := by congr 1; ring
  have h1 : Real.exp (τ / (2 : ℝ) ^ (2.13965 : ℝ)) * Real.exp (-τ) =
      Real.exp (τ * (1 / (2 : ℝ) ^ (2.13965 : ℝ) - 1)) := by rw [← Real.exp_add]; congr 1; ring
  have h2 : Real.exp (τ / (2 : ℝ) ^ (2.13965 : ℝ)) * Real.exp (-τ * (2 : ℝ) ^ (2.13965 : ℝ)) =
      Real.exp (τ * (1 / (2 : ℝ) ^ (2.13965 : ℝ) - (2 : ℝ) ^ (2.13965 : ℝ))) := by
    rw [← Real.exp_add]; congr 1; ring
  have hmul := mul_le_mul_of_nonneg_left (by linarith :
      1 + 2 * (Real.exp (-τ) + Real.exp (-τ * (2 : ℝ) ^ (2.13965 : ℝ))) ≤
        1 + 2 * ∑' n : ℕ, Real.exp (-τ * ((n + 1 : ℕ) : ℝ) ^ (2.13965 : ℝ)))
    (Real.exp_pos (τ / (2 : ℝ) ^ (2.13965 : ℝ))).le
  linarith [two_lt_truncShiftedTheta_pLo τ, h0, h1, h2, hmul]

/-- Full shifted series upper bound at `p = 2.13975`, `τ = 1.9265`. -/
theorem shiftedSeries_pHi_lt_two
    (hs : Summable fun n : ℕ ↦ Real.exp (-1.9265 * ((n + 1 : ℕ) : ℝ) ^ (2.13975 : ℝ))) :
    Real.exp ((1.9265 : ℝ) / (2 : ℝ) ^ (2.13975 : ℝ)) *
      (1 + 2 * ∑' n : ℕ, Real.exp (-1.9265 * ((n + 1 : ℕ) : ℝ) ^ (2.13975 : ℝ))) < 2 := by
  have hs1 : Summable fun n : ℕ ↦ Real.exp (-1.9265 * ((n + 2 : ℕ) : ℝ) ^ (2.13975 : ℝ)) := by
    simpa [Nat.add_assoc] using (summable_nat_add_iff 1).mpr hs
  have hs2 : Summable fun n : ℕ ↦ Real.exp (-1.9265 * ((n + 3 : ℕ) : ℝ) ^ (2.13975 : ℝ)) := by
    simpa [Nat.add_assoc] using (summable_nat_add_iff 2).mpr hs
  have hsplit : (∑' n : ℕ, Real.exp (-1.9265 * ((n + 1 : ℕ) : ℝ) ^ (2.13975 : ℝ))) =
      Real.exp (-1.9265) + Real.exp (-1.9265 * (2 : ℝ) ^ (2.13975 : ℝ)) +
        ∑' n : ℕ, Real.exp (-1.9265 * ((n + 3 : ℕ) : ℝ) ^ (2.13975 : ℝ)) := by
    rw [hs.tsum_eq_zero_add, hs1.tsum_eq_zero_add]; simp [add_assoc]
  have hr_pos : 0 < Real.exp (-1.9265 : ℝ) := Real.exp_pos _
  have hr_lt1 : Real.exp (-1.9265 : ℝ) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  have hs_geom : Summable fun n : ℕ ↦ Real.exp (-1.9265 * (9 : ℝ)) * (Real.exp (-1.9265)) ^ n :=
    (summable_geometric_of_lt_one hr_pos.le hr_lt1).mul_left _
  have htail : (∑' n : ℕ, Real.exp (-1.9265 * ((n + 3 : ℕ) : ℝ) ^ (2.13975 : ℝ))) ≤
      Real.exp (-1.9265 * (9 : ℝ)) / (1 - Real.exp (-1.9265)) := by
    have hle_sum : (∑' n : ℕ, Real.exp (-1.9265 * ((n + 3 : ℕ) : ℝ) ^ (2.13975 : ℝ))) ≤
        ∑' n : ℕ, Real.exp (-1.9265 * (9 : ℝ)) * (Real.exp (-1.9265)) ^ n := by
      refine Summable.tsum_le_tsum (fun n ↦ ?_) hs2 hs_geom
      rw [← Real.exp_nat_mul, ← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have hn3 : (1 : ℝ) ≤ ((n + 3 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ n + 3)
      have hpow := Real.rpow_le_rpow_of_exponent_le hn3 (by norm_num : (2 : ℝ) ≤ 2.13975)
      have hsq : (9 : ℝ) + (n : ℝ) ≤ ((n + 3 : ℕ) : ℝ) ^ (2 : ℝ) := by
        rw [Real.rpow_two]; push_cast; nlinarith
      nlinarith
    rwa [tsum_mul_left, tsum_geometric_of_lt_one hr_pos.le hr_lt1, ← div_eq_mul_inv] at hle_sum
  have hθ_le : 1 + 2 * ∑' n : ℕ, Real.exp (-1.9265 * ((n + 1 : ℕ) : ℝ) ^ (2.13975 : ℝ)) ≤
      1 + 2 * Real.exp (-1.9265) + 2 * Real.exp (-1.9265 * (2 : ℝ) ^ (2.13975 : ℝ)) +
        2 * Real.exp (-1.9265 * (9 : ℝ)) / (1 - Real.exp (-1.9265)) := by
    rw [hsplit]
    linarith [htail, mul_div_assoc (2 : ℝ) (Real.exp (-1.9265 * (9 : ℝ))) (1 - Real.exp (-1.9265))]
  have hsh_le := mul_le_mul_of_nonneg_left hθ_le
    (Real.exp_pos ((1.9265 : ℝ) / (2 : ℝ) ^ (2.13975 : ℝ))).le
  exact hsh_le.trans_lt truncShiftedTheta_pHi_add_tail_lt_two

end Papers.arxiv_2610_14380
