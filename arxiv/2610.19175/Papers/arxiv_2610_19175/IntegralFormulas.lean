/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Artur Kawalec, "Even and Odd Integer Values
of the Secondary Zeta Function", arXiv:2610.19175v1, https://arxiv.org/abs/2610.19175v1.
Copyright (c) 2026 Artur Kawalec, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/). Provided as-is without warranties (Section 5 of
CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original author is implied. See README.md.
-/

public import Papers.arxiv_2610_19175.Defs
public import Papers.arxiv_2610_19175.DifferentialOperator
public import Papers.arxiv_2610_19175.EvenValues
public import Papers.arxiv_2610_19175.FirstZeroLimit

import PaperLib.NumberTheory.LSeries.RiemannHypothesis
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Integral Representations and Direct Integral-Ratio Limit for Secondary Zeta Values

This module formalizes the improper integral representations for even and odd integer values of
the secondary zeta function $Z(s) = \sum_{\gamma > 0} \gamma^{-s}$ and the resulting direct
integral-ratio limit for the first positive zero ordinate $\gamma_1$ in Artur Kawalec,
*Even and Odd Integer Values of the Secondary Zeta Function* (`arXiv:2610.19175v1`):

* `annihilatingOp_centeredLogXi_eq_tsum`: the annihilating operator
  $\mathscr{D}_k = \mathcal{E} \prod_{j=1}^k (\mathcal{E} - 2j)$ commutes termwise with the
  zero expansion $L(x) = \sum_{\gamma > 0} \log(1 + x^2/\gamma^2)$.
* `integrableOn_Ioi_annihilatingOp_centeredLogXi_even`,
  `secondaryZetaReal_two_mul_eq_integral_annihilatingOp`, and
  `secondaryZetaReal_two_mul_eq_integral_annihilatingOp_xi`: convergent improper integral
  representation for $Z(2k)$ ($k \ge 1$).
* `integrableOn_Ioi_centeredLogXi_sub_evenTaylorPoly` and
  `secondaryZetaReal_two_mul_add_one_eq_remainder_integral`:
  Taylor-remainder improper integral representation for $Z(2k + 1)$ ($k \ge 1$).
* `integrableOn_Ioi_annihilatingOp_centeredLogXi_odd` and
  `secondaryZetaReal_two_mul_add_one_eq_integral_annihilatingOp`: annihilating
  differential-operator improper integral representation for $Z(2k + 1)$ ($k \ge 1$).
* `tendsto_annihilatingOp_integral_ratio`: direct
  integral-ratio limit recovering $\gamma_1$ as $k \to \infty$.

All `*_of_rh` conditional companions are proved strictly under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`), while the unconditionalized headline theorems discharge
`RiemannHypothesis` via `PaperLib.RiemannZeta.re_eq_half_of_eq_zero`.
-/

public section

open Filter MeasureTheory Real Set Topology
open scoped BigOperators ENNReal Nat Topology

namespace Papers.arxiv_2610_19175

/-! ### 1. Termwise action of the annihilating operator on `centeredLogXi` under RH -/

private lemma hasDerivAt_pow_div_sq_add_sq_pow (k : ℕ) {γ : ℝ} (hγ : 0 < γ) (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ t ^ (2 * k + 2) / (γ ^ 2 + t ^ 2) ^ (k + 1))
      (2 * ((k + 1 : ℕ) : ℝ) * γ ^ 2 * x ^ (2 * k + 1) / (γ ^ 2 + x ^ 2) ^ (k + 2)) x := by
  have hu : HasDerivAt (fun t : ℝ ↦ t ^ (2 * k + 2))
      (((2 * k + 2 : ℕ) : ℝ) * x ^ (2 * k + 1)) x := by
    simpa using hasDerivAt_pow (2 * k + 2) x
  have hv : HasDerivAt (fun t : ℝ ↦ (γ ^ 2 + t ^ 2) ^ (k + 1))
      (((k + 1 : ℕ) : ℝ) * (γ ^ 2 + x ^ 2) ^ k * (2 * x)) x := by
    have hq : HasDerivAt (fun t : ℝ ↦ γ ^ 2 + t ^ 2) (2 * x) x := by
      simpa using (hasDerivAt_pow 2 x).const_add (γ ^ 2)
    refine ((hasDerivAt_pow (k + 1) (γ ^ 2 + x ^ 2)).comp x hq).congr_deriv ?_
    simp only [Nat.add_sub_cancel]
  refine (hu.div hv (by positivity : (γ ^ 2 + x ^ 2) ^ (k + 1) ≠ 0)).congr_deriv ?_
  have hden : γ ^ 2 + x ^ 2 ≠ 0 := by positivity
  have hpow_k : (γ ^ 2 + x ^ 2) ^ k ≠ 0 := pow_ne_zero k hden
  have hpow_k1 : (γ ^ 2 + x ^ 2) ^ (k + 1) = (γ ^ 2 + x ^ 2) ^ k * (γ ^ 2 + x ^ 2) :=
    pow_succ (γ ^ 2 + x ^ 2) k
  have hpow_k2 : (γ ^ 2 + x ^ 2) ^ (k + 2) = (γ ^ 2 + x ^ 2) ^ k * (γ ^ 2 + x ^ 2) ^ 2 := by
    rw [show k + 2 = k + 1 + 1 by omega, pow_succ, hpow_k1]
    ring
  have hx_pow : x ^ (2 * k + 2) = x ^ (2 * k + 1) * x := pow_succ x (2 * k + 1)
  rw [hpow_k1, hpow_k2, hx_pow]
  push_cast
  field_simp [hden, hpow_k]
  ring

private lemma hasDerivAt_annihilatingOp_singleZeroLog (k : ℕ) {γ : ℝ} (hγ : 0 < γ) (x : ℝ) :
    HasDerivAt (annihilatingOp k (singleZeroLog γ))
      ((-1 : ℝ) ^ k * 2 ^ (k + 1) * (k.factorial : ℝ) *
        (2 * ((k + 1 : ℕ) : ℝ) * γ ^ 2 * x ^ (2 * k + 1) / (γ ^ 2 + x ^ 2) ^ (k + 2))) x := by
  have hfun : annihilatingOp k (singleZeroLog γ) =
      fun t : ℝ ↦ (-1 : ℝ) ^ k * 2 ^ (k + 1) * (k.factorial : ℝ) *
        (t ^ (2 * k + 2) / (γ ^ 2 + t ^ 2) ^ (k + 1)) :=
    funext (annihilatingOp_singleZeroLog k hγ.ne')
  rw [hfun]
  exact (hasDerivAt_pow_div_sq_add_sq_pow k hγ x).const_mul _

private lemma abs_deriv_annihilatingOp_singleZeroLog_le
    (k : ℕ) {γ y R : ℝ} (hγ : 0 < γ) (hy : |y| ≤ R) :
    |(-1 : ℝ) ^ k * 2 ^ (k + 1) * (k.factorial : ℝ) *
        (2 * ((k + 1 : ℕ) : ℝ) * γ ^ 2 * y ^ (2 * k + 1) / (γ ^ 2 + y ^ 2) ^ (k + 2))| ≤
      (2 ^ (k + 2) * ((k + 1).factorial : ℝ) * R ^ (2 * k + 1)) *
        γ ^ (-(2 * ((k + 1 : ℕ) : ℝ))) := by
  have hR : 0 ≤ R := (abs_nonneg y).trans hy
  have hγ2_pos : 0 < γ ^ 2 := sq_pos_of_pos hγ
  have hden_pos : 0 < γ ^ 2 + y ^ 2 := by positivity
  have hden_ge : γ ^ 2 * (γ ^ 2) ^ (k + 1) ≤ (γ ^ 2 + y ^ 2) ^ (k + 2) := by
    have h1 : γ ^ 2 ≤ γ ^ 2 + y ^ 2 := le_add_of_nonneg_right (sq_nonneg y)
    have h2 : (γ ^ 2) ^ (k + 1) ≤ (γ ^ 2 + y ^ 2) ^ (k + 1) :=
      pow_le_pow_left₀ hγ2_pos.le h1 (k + 1)
    rw [show k + 2 = (k + 1) + 1 by omega, pow_succ' (γ ^ 2 + y ^ 2) (k + 1)]
    exact mul_le_mul h1 h2 (pow_nonneg hγ2_pos.le (k + 1)) hden_pos.le
  have hnum_le : γ ^ 2 * |y| ^ (2 * k + 1) ≤ γ ^ 2 * R ^ (2 * k + 1) :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg y) hy (2 * k + 1)) hγ2_pos.le
  have hfrac : γ ^ 2 * |y| ^ (2 * k + 1) / (γ ^ 2 + y ^ 2) ^ (k + 2) ≤
      R ^ (2 * k + 1) * γ ^ (-(2 * ((k + 1 : ℕ) : ℝ))) := by
    calc γ ^ 2 * |y| ^ (2 * k + 1) / (γ ^ 2 + y ^ 2) ^ (k + 2)
        ≤ γ ^ 2 * R ^ (2 * k + 1) / (γ ^ 2 * (γ ^ 2) ^ (k + 1)) := by
          refine div_le_div₀ (by positivity) hnum_le (by positivity) hden_ge
      _ = R ^ (2 * k + 1) / (γ ^ 2) ^ (k + 1) :=
          mul_div_mul_left _ _ hγ2_pos.ne'
      _ = R ^ (2 * k + 1) * γ ^ (-(2 * ((k + 1 : ℕ) : ℝ))) := by
          rw [div_eq_mul_inv, Real.rpow_neg hγ.le,
            show 2 * ((k + 1 : ℕ) : ℝ) = ((2 * (k + 1) : ℕ) : ℝ) by push_cast; ring,
            Real.rpow_natCast, ← pow_mul]
  have hconst :
      2 ^ (k + 1) * (k.factorial : ℝ) * (2 * ((k + 1 : ℕ) : ℝ)) =
        2 ^ (k + 2) * ((k + 1).factorial : ℝ) := by
    have hfac : ((k + 1).factorial : ℝ) = ((k + 1 : ℕ) : ℝ) * (k.factorial : ℝ) := by
      exact_mod_cast Nat.factorial_succ k
    rw [hfac, pow_succ]
    ring
  rw [abs_mul, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
    abs_of_pos (pow_pos two_pos (k + 1)), abs_of_pos (Nat.cast_pos.mpr (Nat.factorial_pos k)),
    abs_div, abs_mul, abs_mul, abs_mul, abs_of_pos two_pos,
    abs_of_pos (Nat.cast_pos.mpr (Nat.succ_pos k)), abs_of_pos hγ2_pos, ← pow_abs,
    abs_of_pos (pow_pos hden_pos (k + 2))]
  calc 2 ^ (k + 1) * (k.factorial : ℝ) *
        (2 * ((k + 1 : ℕ) : ℝ) * γ ^ 2 * |y| ^ (2 * k + 1) / (γ ^ 2 + y ^ 2) ^ (k + 2))
      = (2 ^ (k + 2) * ((k + 1).factorial : ℝ)) *
          (γ ^ 2 * |y| ^ (2 * k + 1) / (γ ^ 2 + y ^ 2) ^ (k + 2)) := by
        rw [← hconst]
        ring
    _ ≤ (2 ^ (k + 2) * ((k + 1).factorial : ℝ)) *
          (R ^ (2 * k + 1) * γ ^ (-(2 * ((k + 1 : ℕ) : ℝ)))) :=
        mul_le_mul_of_nonneg_left hfrac (by positivity)
    _ = (2 ^ (k + 2) * ((k + 1).factorial : ℝ) * R ^ (2 * k + 1)) *
          γ ^ (-(2 * ((k + 1 : ℕ) : ℝ))) := by ring

private lemma hasDerivAt_tsum_annihilatingOp_singleZeroLog (k : ℕ) (z : ℝ) :
    HasDerivAt
      (fun t : ℝ ↦
        ∑' i : Complex.UpperHalfZetaZeroIdx, annihilatingOp k (singleZeroLog (zeroOrdinate i)) t)
      (∑' i : Complex.UpperHalfZetaZeroIdx,
        deriv (annihilatingOp k (singleZeroLog (zeroOrdinate i))) z) z := by
  let R : ℝ := |z| + 1
  have hR : 0 < R := by positivity
  have hp : (1 : ℝ) < (2 * ((k + 1 : ℕ) : ℝ)) := by
    exact_mod_cast (show 1 < 2 * (k + 1) by omega)
  let C : ℝ := 2 ^ (k + 2) * ((k + 1).factorial : ℝ) * R ^ (2 * k + 1)
  have hu :
      Summable (fun i : Complex.UpperHalfZetaZeroIdx ↦
        C * (zeroOrdinate i) ^ (-(2 * ((k + 1 : ℕ) : ℝ)))) :=
    (summable_zeroOrdinate_rpow hp).mul_left C
  have h0 :
      Summable (fun i : Complex.UpperHalfZetaZeroIdx ↦
        annihilatingOp k (singleZeroLog (zeroOrdinate i)) 0) := by
    have hzero :
        (fun i : Complex.UpperHalfZetaZeroIdx ↦
          annihilatingOp k (singleZeroLog (zeroOrdinate i)) 0) = fun _ ↦ 0 := by
      ext i
      rw [annihilatingOp_singleZeroLog k (zeroOrdinate_pos i).ne' 0,
        zero_pow (by omega : 2 * k + 2 ≠ 0), zero_div, mul_zero]
    rw [hzero]
    exact summable_zero
  refine hasDerivAt_tsum_of_isPreconnected hu Metric.isOpen_ball (convex_ball 0 R).isPreconnected
    (fun i y _ ↦ ?_) (fun i y hy ↦ ?_) (Metric.mem_ball_self hR) h0
    (Metric.mem_ball.mpr (by simp [R]))
  · rw [(hasDerivAt_annihilatingOp_singleZeroLog k (zeroOrdinate_pos i) y).deriv]
    exact hasDerivAt_annihilatingOp_singleZeroLog k (zeroOrdinate_pos i) y
  · have hy_lt : |y| ≤ R := (by simpa [Real.dist_eq] using Metric.mem_ball.mp hy : |y| < R).le
    rw [(hasDerivAt_annihilatingOp_singleZeroLog k (zeroOrdinate_pos i) y).deriv, Real.norm_eq_abs]
    exact abs_deriv_annihilatingOp_singleZeroLog_le k (zeroOrdinate_pos i) hy_lt

private lemma summable_annihilatingOp_singleZeroLog (k : ℕ) (x : ℝ) :
    Summable (fun i : Complex.UpperHalfZetaZeroIdx ↦
      annihilatingOp k (singleZeroLog (zeroOrdinate i)) x) := by
  let R : ℝ := |x| + 1
  have hR : 0 < R := by positivity
  have hp : (1 : ℝ) < (2 * ((k + 1 : ℕ) : ℝ)) := by
    exact_mod_cast (show 1 < 2 * (k + 1) by omega)
  let C : ℝ := 2 ^ (k + 2) * ((k + 1).factorial : ℝ) * R ^ (2 * k + 1)
  have hu :
      Summable (fun i : Complex.UpperHalfZetaZeroIdx ↦
        C * (zeroOrdinate i) ^ (-(2 * ((k + 1 : ℕ) : ℝ)))) :=
    (summable_zeroOrdinate_rpow hp).mul_left C
  have h0 :
      Summable (fun i : Complex.UpperHalfZetaZeroIdx ↦
        annihilatingOp k (singleZeroLog (zeroOrdinate i)) 0) := by
    have hzero :
        (fun i : Complex.UpperHalfZetaZeroIdx ↦
          annihilatingOp k (singleZeroLog (zeroOrdinate i)) 0) = fun _ ↦ 0 := by
      ext i
      rw [annihilatingOp_singleZeroLog k (zeroOrdinate_pos i).ne' 0,
        zero_pow (by omega : 2 * k + 2 ≠ 0), zero_div, mul_zero]
    rw [hzero]
    exact summable_zero
  refine summable_of_summable_hasFDerivAt_of_isPreconnected hu Metric.isOpen_ball
    (convex_ball 0 R).isPreconnected
    (fun i y _ ↦ (hasDerivAt_annihilatingOp_singleZeroLog k (zeroOrdinate_pos i) y).hasFDerivAt)
    (fun i y hy ↦ ?_) (Metric.mem_ball_self hR) h0 (Metric.mem_ball.mpr (by simp [R]))
  have hy_lt : |y| ≤ R := (by simpa [Real.dist_eq] using Metric.mem_ball.mp hy : |y| < R).le
  have hbound := abs_deriv_annihilatingOp_singleZeroLog_le k (zeroOrdinate_pos i) hy_lt
  refine ContinuousLinearMap.opNorm_le_bound _
    (mul_nonneg (by positivity) (Real.rpow_nonneg (zeroOrdinate_pos i).le _)) fun v ↦ ?_
  rw [ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul, Real.norm_eq_abs, abs_mul]
  exact (mul_le_mul_of_nonneg_left hbound (abs_nonneg v)).trans_eq (mul_comm _ _)

private lemma summable_deriv_annihilatingOp_singleZeroLog (k : ℕ) (x : ℝ) :
    Summable
      (fun i : Complex.UpperHalfZetaZeroIdx ↦
        deriv (annihilatingOp k (singleZeroLog (zeroOrdinate i))) x) := by
  have hp : (1 : ℝ) < (2 * ((k + 1 : ℕ) : ℝ)) := by
    exact_mod_cast (show 1 < 2 * (k + 1) by omega)
  let C : ℝ := 2 ^ (k + 2) * ((k + 1).factorial : ℝ) * |x| ^ (2 * k + 1)
  refine ((summable_zeroOrdinate_rpow hp).mul_left C).of_norm_bounded fun i ↦ ?_
  rw [(hasDerivAt_annihilatingOp_singleZeroLog k (zeroOrdinate_pos i) x).deriv, Real.norm_eq_abs]
  exact abs_deriv_annihilatingOp_singleZeroLog_le k (zeroOrdinate_pos i) le_rfl

/-- Under the Riemann hypothesis (explicit hypothesis form), the annihilating differential
operator $\mathscr{D}_k$ commutes termwise with the zero expansion
$L(x) = \sum_{\gamma > 0} \log(1 + x^2 / \gamma^2)$ on $\mathbb{R}$. -/
theorem annihilatingOp_centeredLogXi_eq_tsum_of_rh (hRH : RiemannHypothesis) (k : ℕ) (x : ℝ) :
    annihilatingOp k centeredLogXi x =
      ∑' i : Complex.UpperHalfZetaZeroIdx, annihilatingOp k (singleZeroLog (zeroOrdinate i)) x := by
  induction k generalizing x with
  | zero =>
    rw [annihilatingOp_zero, MeasureTheory.eulerHomogOp_apply, smul_eq_mul,
      deriv_centeredLogXi_eq_tsum_of_rh hRH x]
    have hsum :
        Summable (fun i : Complex.UpperHalfZetaZeroIdx ↦
          2 * x / ((zeroOrdinate i) ^ 2 + x ^ 2)) := by
      refine ((summable_zeroOrdinate_rpow (by norm_num : (1 : ℝ) < 2)).mul_left
        (2 * |x|)).of_norm_bounded fun i ↦ ?_
      have hγ := zeroOrdinate_pos i
      have hden_ge : (zeroOrdinate i) ^ 2 ≤ (zeroOrdinate i) ^ 2 + x ^ 2 :=
        le_add_of_nonneg_right (sq_nonneg x)
      rw [Real.norm_eq_abs, abs_div, abs_mul, abs_of_pos zero_lt_two,
        abs_of_pos (by positivity : 0 < (zeroOrdinate i) ^ 2 + x ^ 2)]
      calc 2 * |x| / ((zeroOrdinate i) ^ 2 + x ^ 2)
          ≤ 2 * |x| / (zeroOrdinate i) ^ 2 := by gcongr
        _ = (2 * |x|) * (zeroOrdinate i) ^ (-2 : ℝ) := by
            rw [div_eq_mul_inv, Real.rpow_neg hγ.le, Real.rpow_two]
    rw [← hsum.tsum_mul_left]
    refine tsum_congr fun i ↦ ?_
    rw [annihilatingOp_singleZeroLog 0 (zeroOrdinate_pos i).ne' x]
    simp only [pow_zero, one_mul, zero_add, pow_one, Nat.factorial_zero, Nat.cast_one, mul_one]
    ring
  | succ k ih =>
    have hfun : annihilatingOp k centeredLogXi =
        fun t : ℝ ↦
          ∑' i : Complex.UpperHalfZetaZeroIdx,
            annihilatingOp k (singleZeroLog (zeroOrdinate i)) t :=
      funext ih
    rw [annihilatingOp_succ_apply, MeasureTheory.eulerHomogOp_apply, smul_eq_mul, hfun,
      (hasDerivAt_tsum_annihilatingOp_singleZeroLog k x).deriv]
    have hd_sum := summable_deriv_annihilatingOp_singleZeroLog k x
    have ha_sum := summable_annihilatingOp_singleZeroLog k x
    rw [← hd_sum.tsum_mul_left, ← ha_sum.tsum_mul_left,
      ← (hd_sum.mul_left x).tsum_sub (ha_sum.mul_left (2 * ((k + 1 : ℕ) : ℝ)))]
    refine tsum_congr fun i ↦ ?_
    rw [annihilatingOp_succ_apply, MeasureTheory.eulerHomogOp_apply, smul_eq_mul]

/-- The annihilating differential operator $\mathscr{D}_k$ commutes termwise with the zero
expansion $L(x) = \sum_{\gamma > 0} \log(1 + x^2 / \gamma^2)$ on $\mathbb{R}$ (discharging
`RiemannHypothesis` via `PaperLib.RiemannZeta.re_eq_half_of_eq_zero`). -/
theorem annihilatingOp_centeredLogXi_eq_tsum (k : ℕ) (x : ℝ) :
    annihilatingOp k centeredLogXi x =
      ∑' i : Complex.UpperHalfZetaZeroIdx, annihilatingOp k (singleZeroLog (zeroOrdinate i)) x :=
  annihilatingOp_centeredLogXi_eq_tsum_of_rh PaperLib.RiemannZeta.re_eq_half_of_eq_zero k x

/-! ### 2. Tonelli interchange helper on `(0, ∞)` -/

private lemma tonelli_tsum_Ioi {g : Complex.UpperHalfZetaZeroIdx → ℝ → ℝ} {G : ℝ → ℝ}
    (hg_meas : ∀ i : Complex.UpperHalfZetaZeroIdx, Measurable (g i))
    (hG_meas : Measurable G)
    (hg_nonneg : ∀ (i : Complex.UpperHalfZetaZeroIdx) {x : ℝ}, x ∈ Ioi (0 : ℝ) → 0 ≤ g i x)
    (hG_sum : ∀ {x : ℝ}, x ∈ Ioi (0 : ℝ) →
      Summable (fun i : Complex.UpperHalfZetaZeroIdx ↦ g i x))
    (hG_eq : ∀ {x : ℝ}, x ∈ Ioi (0 : ℝ) →
      G x = ∑' i : Complex.UpperHalfZetaZeroIdx, g i x)
    (hg_int : ∀ i : Complex.UpperHalfZetaZeroIdx, IntegrableOn (g i) (Ioi 0))
    (hsum_int : Summable (fun i : Complex.UpperHalfZetaZeroIdx ↦ ∫ x in Ioi (0 : ℝ), g i x)) :
    IntegrableOn G (Ioi 0) ∧
      ∫ x in Ioi (0 : ℝ), G x = ∑' i : Complex.UpperHalfZetaZeroIdx, ∫ x in Ioi (0 : ℝ), g i x := by
  let μ : Measure ℝ := volume.restrict (Ioi (0 : ℝ))
  have hG_nonneg_ae : ∀ᵐ x ∂μ, 0 ≤ G x := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    rw [hG_eq hx]
    exact tsum_nonneg fun i ↦ hg_nonneg i hx
  have hG_ofReal_ae :
      (fun x : ℝ ↦ ENNReal.ofReal (G x)) =ᵐ[μ]
        (fun x : ℝ ↦ ∑' i : Complex.UpperHalfZetaZeroIdx, ENNReal.ofReal (g i x)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    rw [hG_eq hx, ENNReal.ofReal_tsum_of_nonneg (fun i ↦ hg_nonneg i hx) (hG_sum hx)]
  have hlint_term : ∀ i : Complex.UpperHalfZetaZeroIdx,
      (∫⁻ x, ENNReal.ofReal (g i x) ∂μ) = ENNReal.ofReal (∫ x, g i x ∂μ) := fun i ↦
    (ofReal_integral_eq_lintegral_ofReal (hg_int i)
      (ae_restrict_of_forall_mem measurableSet_Ioi fun _ hx ↦ hg_nonneg i hx)).symm
  have hint_nonneg : ∀ i : Complex.UpperHalfZetaZeroIdx, 0 ≤ ∫ x, g i x ∂μ := fun i ↦
    integral_nonneg_of_ae (ae_restrict_of_forall_mem measurableSet_Ioi fun _ hx ↦ hg_nonneg i hx)
  have hcnt_univ : (Set.univ : Set Complex.UpperHalfZetaZeroIdx).Countable := by
    have hsupp :
        Function.support (fun i : Complex.UpperHalfZetaZeroIdx ↦ (zeroOrdinate i) ^ (-2 : ℝ)) =
          Set.univ := by
      ext i
      simp [(zeroOrdinate_pos i).ne']
    rw [← hsupp]
    exact (summable_zeroOrdinate_rpow (by norm_num : (1 : ℝ) < 2)).countable_support
  have : Countable Complex.UpperHalfZetaZeroIdx := Set.countable_univ_iff.mp hcnt_univ
  have hlint_G :
      (∫⁻ x, ENNReal.ofReal (G x) ∂μ) =
        ENNReal.ofReal (∑' i : Complex.UpperHalfZetaZeroIdx, ∫ x, g i x ∂μ) := by
    rw [lintegral_congr_ae hG_ofReal_ae,
      lintegral_tsum (fun i ↦ (hg_meas i).ennreal_ofReal.aemeasurable)]
    simp_rw [hlint_term]
    rw [ENNReal.ofReal_tsum_of_nonneg hint_nonneg hsum_int]
  have hG_int : Integrable G μ := by
    refine ⟨hG_meas.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal hG_nonneg_ae, hlint_G]
    exact ENNReal.ofReal_lt_top
  refine ⟨hG_int, ?_⟩
  have hofReal_eq :
      ENNReal.ofReal (∫ x, G x ∂μ) =
        ENNReal.ofReal (∑' i : Complex.UpperHalfZetaZeroIdx, ∫ x, g i x ∂μ) := by
    rw [ofReal_integral_eq_lintegral_ofReal hG_int hG_nonneg_ae, hlint_G]
  exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg_of_ae hG_nonneg_ae)
    (tsum_nonneg hint_nonneg)).mp hofReal_eq

/-! ### 3. Even-value differential-operator integral -/

private lemma measurable_annihilatingOp_singleZeroLog (k : ℕ) {γ : ℝ} (hγ : 0 < γ) :
    Measurable (annihilatingOp k (singleZeroLog γ)) := by
  rw [show annihilatingOp k (singleZeroLog γ) =
      fun t : ℝ ↦ (-1 : ℝ) ^ k * 2 ^ (k + 1) * (k.factorial : ℝ) *
        (t ^ (2 * k + 2) / (γ ^ 2 + t ^ 2) ^ (k + 1)) from
    funext (annihilatingOp_singleZeroLog k hγ.ne')]
  have hcont : Continuous (fun t : ℝ ↦ (-1 : ℝ) ^ k * 2 ^ (k + 1) * (k.factorial : ℝ) *
      (t ^ (2 * k + 2) / (γ ^ 2 + t ^ 2) ^ (k + 1))) := by
    fun_prop (disch := intro t; positivity)
  exact hcont.measurable

private lemma measurable_annihilatingOp_centeredLogXi (k : ℕ) :
    Measurable (annihilatingOp k centeredLogXi) :=
  (contDiff_annihilatingOp k 0 (contDiff_centeredLogXi.of_le le_top)).continuous.measurable

private lemma neg_one_pow_mul_self (k : ℕ) : (-1 : ℝ) ^ k * (-1 : ℝ) ^ k = 1 := by
  rw [← pow_add, ← two_mul, pow_mul]
  norm_num

private lemma summable_of_integral_eq_const_mul_rpow
    {g : Complex.UpperHalfZetaZeroIdx → ℝ → ℝ} {c p : ℝ} (hp : 1 < p)
    (hterm_int : ∀ i : Complex.UpperHalfZetaZeroIdx,
      ∫ x in Ioi (0 : ℝ), g i x = c * (zeroOrdinate i) ^ (-p)) :
    Summable (fun i : Complex.UpperHalfZetaZeroIdx ↦ ∫ x in Ioi (0 : ℝ), g i x) := by
  simp_rw [hterm_int]
  exact (summable_zeroOrdinate_rpow hp).mul_left _

private lemma tonelli_annihilatingOp_centeredLogXi_even
    (hRH : RiemannHypothesis) {k : ℕ} (hk : 1 ≤ k) :
    IntegrableOn
      (fun x : ℝ ↦ (-1 : ℝ) ^ k * (annihilatingOp k centeredLogXi x / x ^ (2 * k + 1)))
      (Ioi 0) ∧
    ∫ x in Ioi (0 : ℝ), (-1 : ℝ) ^ k * (annihilatingOp k centeredLogXi x / x ^ (2 * k + 1)) =
      (2 ^ k * ((k - 1).factorial : ℝ)) * secondaryZetaReal (2 * k) := by
  let g : Complex.UpperHalfZetaZeroIdx → ℝ → ℝ := fun i x ↦
    (-1 : ℝ) ^ k * (annihilatingOp k (singleZeroLog (zeroOrdinate i)) x / x ^ (2 * k + 1))
  let G : ℝ → ℝ := fun x ↦
    (-1 : ℝ) ^ k * (annihilatingOp k centeredLogXi x / x ^ (2 * k + 1))
  have hp : (1 : ℝ) < (2 * (k : ℝ)) := by
    exact_mod_cast (show 1 < 2 * k by omega)
  have hterm_int : ∀ i : Complex.UpperHalfZetaZeroIdx,
      ∫ x in Ioi (0 : ℝ), g i x =
        (2 ^ k * ((k - 1).factorial : ℝ)) * (zeroOrdinate i) ^ (-(2 * (k : ℝ))) := fun i ↦ by
    dsimp only [g]
    rw [MeasureTheory.integral_const_mul,
      integral_Ioi_annihilatingOp_singleZeroLog_even hk (zeroOrdinate_pos i)]
    calc (-1 : ℝ) ^ k * ((-1 : ℝ) ^ k * 2 ^ k * ((k - 1).factorial : ℝ) *
          (zeroOrdinate i) ^ (-(2 * (k : ℝ))))
        = ((-1 : ℝ) ^ k * (-1 : ℝ) ^ k) * (2 ^ k * ((k - 1).factorial : ℝ)) *
            (zeroOrdinate i) ^ (-(2 * (k : ℝ))) := by ring
      _ = (2 ^ k * ((k - 1).factorial : ℝ)) * (zeroOrdinate i) ^ (-(2 * (k : ℝ))) := by
          rw [neg_one_pow_mul_self k, one_mul]
  have hsum_int := summable_of_integral_eq_const_mul_rpow hp hterm_int
  obtain ⟨hG_int, hG_eq_int⟩ := tonelli_tsum_Ioi (g := g) (G := G)
    (fun i ↦ measurable_const.mul
      ((measurable_annihilatingOp_singleZeroLog k (zeroOrdinate_pos i)).div
        (measurable_id.pow_const _)))
    (measurable_const.mul
      ((measurable_annihilatingOp_centeredLogXi k).div (measurable_id.pow_const _)))
    (fun i x hx ↦ by
      have hx0 : 0 < x := mem_Ioi.mp hx
      dsimp only [g]
      rw [annihilatingOp_singleZeroLog k (zeroOrdinate_pos i).ne' x]
      have hrew : (-1 : ℝ) ^ k * ((-1 : ℝ) ^ k * 2 ^ (k + 1) * (k.factorial : ℝ) *
            (x ^ (2 * k + 2) / ((zeroOrdinate i) ^ 2 + x ^ 2) ^ (k + 1)) / x ^ (2 * k + 1)) =
          2 ^ (k + 1) * (k.factorial : ℝ) *
            (x ^ (2 * k + 2) / ((zeroOrdinate i) ^ 2 + x ^ 2) ^ (k + 1)) / x ^ (2 * k + 1) := by
        calc (-1 : ℝ) ^ k * ((-1 : ℝ) ^ k * 2 ^ (k + 1) * (k.factorial : ℝ) *
              (x ^ (2 * k + 2) / ((zeroOrdinate i) ^ 2 + x ^ 2) ^ (k + 1)) / x ^ (2 * k + 1))
            = ((-1 : ℝ) ^ k * (-1 : ℝ) ^ k) * (2 ^ (k + 1) * (k.factorial : ℝ) *
                (x ^ (2 * k + 2) / ((zeroOrdinate i) ^ 2 + x ^ 2) ^ (k + 1)) /
                x ^ (2 * k + 1)) := by
              ring
          _ = 2 ^ (k + 1) * (k.factorial : ℝ) *
                (x ^ (2 * k + 2) / ((zeroOrdinate i) ^ 2 + x ^ 2) ^ (k + 1)) /
                x ^ (2 * k + 1) := by
              rw [neg_one_pow_mul_self k, one_mul]
      rw [hrew]
      positivity)
    (fun {x} _ ↦ ((summable_annihilatingOp_singleZeroLog k x).div_const _).mul_left _)
    (fun {x} _ ↦ by
      dsimp only [G, g]
      have hsum_x := summable_annihilatingOp_singleZeroLog k x
      rw [annihilatingOp_centeredLogXi_eq_tsum_of_rh hRH k x,
        (hsum_x.div_const _).tsum_mul_left]
      simp_rw [div_eq_mul_inv]
      rw [hsum_x.tsum_mul_right])
    (fun i ↦
      (integrableOn_Ioi_annihilatingOp_singleZeroLog_even hk (zeroOrdinate_pos i)).const_mul _)
    hsum_int
  refine ⟨hG_int, ?_⟩
  rw [hG_eq_int]
  simp_rw [hterm_int]
  rw [(summable_zeroOrdinate_rpow hp).tsum_mul_left, secondaryZetaReal_def]

/-- Integrability of $\mathscr{D}_k L(x) / x^{2k+1}$ on $(0, \infty)$ for $k \ge 1$ under RH
(explicit hypothesis form, Theorem 3.1). -/
theorem integrableOn_Ioi_annihilatingOp_centeredLogXi_even_of_rh
    (hRH : RiemannHypothesis) {k : ℕ} (hk : 1 ≤ k) :
    IntegrableOn (fun x ↦ annihilatingOp k centeredLogXi x / x ^ (2 * k + 1)) (Ioi 0) := by
  have hmul :
      IntegrableOn
        (fun x : ℝ ↦ (-1 : ℝ) ^ k *
          ((-1 : ℝ) ^ k * (annihilatingOp k centeredLogXi x / x ^ (2 * k + 1))))
        (Ioi 0) :=
    (tonelli_annihilatingOp_centeredLogXi_even hRH hk).1.const_mul ((-1 : ℝ) ^ k)
  refine hmul.congr_fun (fun x _ ↦ ?_) measurableSet_Ioi
  calc (-1 : ℝ) ^ k * ((-1 : ℝ) ^ k * (annihilatingOp k centeredLogXi x / x ^ (2 * k + 1)))
      = ((-1 : ℝ) ^ k * (-1 : ℝ) ^ k) *
          (annihilatingOp k centeredLogXi x / x ^ (2 * k + 1)) := by ring
    _ = annihilatingOp k centeredLogXi x / x ^ (2 * k + 1) := by
        rw [neg_one_pow_mul_self k, one_mul]

/-- Integrability of $\mathscr{D}_k L(x) / x^{2k+1}$ on $(0, \infty)$ for $k \ge 1$ (Theorem 3.1,
discharging `RiemannHypothesis` via `PaperLib.RiemannZeta.re_eq_half_of_eq_zero`). -/
theorem integrableOn_Ioi_annihilatingOp_centeredLogXi_even {k : ℕ} (hk : 1 ≤ k) :
    IntegrableOn (fun x ↦ annihilatingOp k centeredLogXi x / x ^ (2 * k + 1)) (Ioi 0) :=
  integrableOn_Ioi_annihilatingOp_centeredLogXi_even_of_rh
    PaperLib.RiemannZeta.re_eq_half_of_eq_zero hk

/-- Even-value differential-operator integral (`\label{eq:evenoperatorintegral}`, Theorem 3.1,
explicit RH hypothesis form):
$Z(2k) = \frac{(-1)^k}{2^k (k - 1)!}
\int_0^\infty \frac{\mathscr{D}_k L(x)}{x^{2k+1}} \, \mathrm{d}x$ for $k \ge 1$. -/
theorem secondaryZetaReal_two_mul_eq_integral_annihilatingOp_of_rh
    (hRH : RiemannHypothesis) {k : ℕ} (hk : 1 ≤ k) :
    secondaryZetaReal (2 * k) =
      (-1 : ℝ) ^ k / (2 ^ k * ((k - 1).factorial : ℝ)) *
        ∫ x in Ioi (0 : ℝ), annihilatingOp k centeredLogXi x / x ^ (2 * k + 1) := by
  have h := (tonelli_annihilatingOp_centeredLogXi_even hRH hk).2
  rw [MeasureTheory.integral_const_mul] at h
  have h2_ne : (2 : ℝ) ^ k ≠ 0 := pow_ne_zero k two_ne_zero
  have hfac_ne : (((k - 1).factorial : ℕ) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (k - 1))
  calc secondaryZetaReal (2 * k)
      = ((-1 : ℝ) ^ k * (-1 : ℝ) ^ k) / (2 ^ k * ((k - 1).factorial : ℝ)) *
          ((2 ^ k * ((k - 1).factorial : ℝ)) * secondaryZetaReal (2 * k)) := by
        rw [neg_one_pow_mul_self k]
        field_simp [h2_ne, hfac_ne]
    _ = ((-1 : ℝ) ^ k * (-1 : ℝ) ^ k) / (2 ^ k * ((k - 1).factorial : ℝ)) *
          ((-1 : ℝ) ^ k * ∫ x in Ioi (0 : ℝ),
            annihilatingOp k centeredLogXi x / x ^ (2 * k + 1)) := by
        rw [← h]
    _ = (-1 : ℝ) ^ k / (2 ^ k * ((k - 1).factorial : ℝ)) *
          ((-1 : ℝ) ^ k * (-1 : ℝ) ^ k) *
          ∫ x in Ioi (0 : ℝ), annihilatingOp k centeredLogXi x / x ^ (2 * k + 1) := by
        ring
    _ = (-1 : ℝ) ^ k / (2 ^ k * ((k - 1).factorial : ℝ)) *
          ∫ x in Ioi (0 : ℝ), annihilatingOp k centeredLogXi x / x ^ (2 * k + 1) := by
        rw [neg_one_pow_mul_self k, mul_one]

/-- Even-value differential-operator integral (`\label{eq:evenoperatorintegral}`, Theorem 3.1):
$Z(2k) = \frac{(-1)^k}{2^k (k - 1)!}
\int_0^\infty \frac{\mathscr{D}_k L(x)}{x^{2k+1}} \, \mathrm{d}x$ for every integer $k \ge 1$
(discharging `RiemannHypothesis` via `PaperLib.RiemannZeta.re_eq_half_of_eq_zero`). -/
theorem secondaryZetaReal_two_mul_eq_integral_annihilatingOp {k : ℕ} (hk : 1 ≤ k) :
    secondaryZetaReal (2 * k) =
      (-1 : ℝ) ^ k / (2 ^ k * ((k - 1).factorial : ℝ)) *
        ∫ x in Ioi (0 : ℝ), annihilatingOp k centeredLogXi x / x ^ (2 * k + 1) :=
  secondaryZetaReal_two_mul_eq_integral_annihilatingOp_of_rh
    PaperLib.RiemannZeta.re_eq_half_of_eq_zero hk

/-- Explicit $\xi$-ratio form of the even-value differential-operator integral
(`\label{eq:evenoperatorxi}`, Theorem 3.1, explicit RH hypothesis form) for $k \ge 1$. -/
theorem secondaryZetaReal_two_mul_eq_integral_annihilatingOp_xi_of_rh
    (hRH : RiemannHypothesis) {k : ℕ} (hk : 1 ≤ k) :
    secondaryZetaReal (2 * k) =
      (-1 : ℝ) ^ k / (2 ^ k * ((k - 1).factorial : ℝ)) *
        ∫ x in Ioi (0 : ℝ),
          annihilatingOp k
            (fun t ↦ Real.log ((riemannXi ((t : ℂ) + 1 / 2)).re / (riemannXi (1 / 2)).re)) x /
            x ^ (2 * k + 1) :=
  secondaryZetaReal_two_mul_eq_integral_annihilatingOp_of_rh hRH hk

/-- Explicit $\xi$-ratio form of the even-value differential-operator integral
(`\label{eq:evenoperatorxi}`, Theorem 3.1) for every integer $k \ge 1$ (discharging
`RiemannHypothesis` via `PaperLib.RiemannZeta.re_eq_half_of_eq_zero`). -/
theorem secondaryZetaReal_two_mul_eq_integral_annihilatingOp_xi {k : ℕ} (hk : 1 ≤ k) :
    secondaryZetaReal (2 * k) =
      (-1 : ℝ) ^ k / (2 ^ k * ((k - 1).factorial : ℝ)) *
        ∫ x in Ioi (0 : ℝ),
          annihilatingOp k
            (fun t ↦ Real.log ((riemannXi ((t : ℂ) + 1 / 2)).re / (riemannXi (1 / 2)).re)) x /
            x ^ (2 * k + 1) :=
  secondaryZetaReal_two_mul_eq_integral_annihilatingOp_xi_of_rh
    PaperLib.RiemannZeta.re_eq_half_of_eq_zero hk

/-! ### 4. Odd-value Taylor-remainder integral -/

private noncomputable def scaledSingleZeroRemainder (k : ℕ) (γ x : ℝ) : ℝ :=
  singleZeroLog γ x -
    ∑ m ∈ Finset.Icc 1 k, (-1 : ℝ) ^ (m + 1) * (γ ^ (-(2 * (m : ℝ))) / (m : ℝ)) * x ^ (2 * m)

private lemma scaledSingleZeroRemainder_eq_singleZeroRemainder
    (k : ℕ) {γ : ℝ} (hγ : 0 < γ) (x : ℝ) :
    scaledSingleZeroRemainder k γ x = singleZeroRemainder k (x / γ) := by
  simp only [scaledSingleZeroRemainder, singleZeroLog_def, singleZeroRemainder_def]
  congr 1
  · congr 1
    rw [div_pow]
  · refine Finset.sum_congr rfl fun m _ ↦ ?_
    have hrpow : γ ^ (-(2 * (m : ℝ))) = (γ ^ (2 * m))⁻¹ := by
      rw [Real.rpow_neg hγ.le, show (2 : ℝ) * (m : ℝ) = ((2 * m : ℕ) : ℝ) by push_cast; ring,
        Real.rpow_natCast]
    rw [hrpow, div_pow]
    field_simp [pow_ne_zero (2 * m) hγ.ne']

private lemma centeredLogXi_sub_evenTaylorPoly_eq_tsum
    (hRH : RiemannHypothesis) (k : ℕ) (x : ℝ) :
    centeredLogXi x - evenTaylorPoly k x =
      ∑' i : Complex.UpperHalfZetaZeroIdx, scaledSingleZeroRemainder k (zeroOrdinate i) x := by
  have hsum_log :
      Summable (fun i : Complex.UpperHalfZetaZeroIdx ↦ singleZeroLog (zeroOrdinate i) x) :=
    summable_singleZeroLog x
  have hterm_sum : ∀ m ∈ Finset.Icc 1 k,
      Summable (fun i : Complex.UpperHalfZetaZeroIdx ↦
        (-1 : ℝ) ^ (m + 1) * ((zeroOrdinate i) ^ (-(2 * (m : ℝ))) / (m : ℝ)) * x ^ (2 * m)) := by
    intro m hm
    have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
    have hp : (1 : ℝ) < (2 * (m : ℝ)) := by exact_mod_cast (show 1 < 2 * m by omega)
    have hrew :
        (fun i : Complex.UpperHalfZetaZeroIdx ↦
          (-1 : ℝ) ^ (m + 1) * ((zeroOrdinate i) ^ (-(2 * (m : ℝ))) / (m : ℝ)) * x ^ (2 * m)) =
        fun i : Complex.UpperHalfZetaZeroIdx ↦
          ((-1 : ℝ) ^ (m + 1) * x ^ (2 * m) / (m : ℝ)) * (zeroOrdinate i) ^ (-(2 * (m : ℝ))) := by
      ext i
      ring
    rw [hrew]
    exact (summable_zeroOrdinate_rpow hp).mul_left _
  have hpoly_eq : evenTaylorPoly k x =
      ∑' i : Complex.UpperHalfZetaZeroIdx,
        ∑ m ∈ Finset.Icc 1 k,
          (-1 : ℝ) ^ (m + 1) * ((zeroOrdinate i) ^ (-(2 * (m : ℝ))) / (m : ℝ)) * x ^ (2 * m) := by
    rw [evenTaylorPoly_def, Summable.tsum_finsetSum hterm_sum]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
    have hp : (1 : ℝ) < (2 * (m : ℝ)) := by exact_mod_cast (show 1 < 2 * m by omega)
    rw [secondaryZetaReal_def]
    have hfactor :
        (-1 : ℝ) ^ (m + 1) *
            ((∑' i : Complex.UpperHalfZetaZeroIdx, (zeroOrdinate i) ^ (-(2 * (m : ℝ)))) /
              (m : ℝ)) * x ^ (2 * m) =
          ((-1 : ℝ) ^ (m + 1) * x ^ (2 * m) / (m : ℝ)) *
            ∑' i : Complex.UpperHalfZetaZeroIdx, (zeroOrdinate i) ^ (-(2 * (m : ℝ))) := by ring
    rw [hfactor, ← (summable_zeroOrdinate_rpow hp).tsum_mul_left]
    refine tsum_congr fun i ↦ ?_
    ring
  have hsum_poly :
      Summable (fun i : Complex.UpperHalfZetaZeroIdx ↦
        ∑ m ∈ Finset.Icc 1 k,
          (-1 : ℝ) ^ (m + 1) * ((zeroOrdinate i) ^ (-(2 * (m : ℝ))) / (m : ℝ)) * x ^ (2 * m)) :=
    summable_sum hterm_sum
  rw [centeredLogXi_eq_tsum_singleZeroLog_of_rh hRH x, hpoly_eq, ← hsum_log.tsum_sub hsum_poly]
  rfl

private lemma integrableOn_Ioi_scaledSingleZeroRemainder_div
    {k : ℕ} (hk : 1 ≤ k) {γ : ℝ} (hγ : 0 < γ) :
    IntegrableOn (fun x : ℝ ↦ scaledSingleZeroRemainder k γ x / x ^ (2 * k + 2)) (Ioi 0) := by
  have hbase : IntegrableOn
      (fun x : ℝ ↦ γ ^ (-(2 * (k : ℝ) + 2)) *
        (singleZeroRemainder k (γ⁻¹ * x) / (γ⁻¹ * x) ^ (2 * k + 2))) (Ioi 0) := by
    have hcomp :
        IntegrableOn
          (fun x : ℝ ↦ singleZeroRemainder k (γ⁻¹ * x) / (γ⁻¹ * x) ^ (2 * k + 2)) (Ioi 0) := by
      have hiff := integrableOn_Ioi_comp_mul_left_iff
        (f := fun y : ℝ ↦ singleZeroRemainder k y / y ^ (2 * k + 2))
        (c := 0) (inv_pos.mpr hγ)
      rw [mul_zero] at hiff
      exact hiff.mpr (integrableOn_Ioi_singleZeroRemainder_div hk)
    exact hcomp.const_mul _
  refine hbase.congr_fun (fun x hx ↦ ?_) measurableSet_Ioi
  have hx0 : 0 < x := mem_Ioi.mp hx
  dsimp only
  rw [scaledSingleZeroRemainder_eq_singleZeroRemainder k hγ x]
  have hrpow : γ ^ (-(2 * (k : ℝ) + 2)) = (γ ^ (2 * k + 2))⁻¹ := by
    rw [Real.rpow_neg hγ.le, show 2 * (k : ℝ) + 2 = ((2 * k + 2 : ℕ) : ℝ) by push_cast; ring,
      Real.rpow_natCast]
  rw [hrpow, show γ⁻¹ * x = x / γ by ring, div_pow]
  field_simp [pow_ne_zero (2 * k + 2) hγ.ne', pow_ne_zero (2 * k + 2) hx0.ne']

private lemma tonelli_centeredLogXi_sub_evenTaylorPoly
    (hRH : RiemannHypothesis) {k : ℕ} (hk : 1 ≤ k) :
    IntegrableOn
      (fun x : ℝ ↦ (-1 : ℝ) ^ k * ((centeredLogXi x - evenTaylorPoly k x) / x ^ (2 * k + 2)))
      (Ioi 0) ∧
    ∫ x in Ioi (0 : ℝ), (-1 : ℝ) ^ k * ((centeredLogXi x - evenTaylorPoly k x) / x ^ (2 * k + 2)) =
      (Real.pi / (2 * (k : ℝ) + 1)) * secondaryZetaReal (2 * k + 1) := by
  let g : Complex.UpperHalfZetaZeroIdx → ℝ → ℝ := fun i x ↦
    (-1 : ℝ) ^ k * (scaledSingleZeroRemainder k (zeroOrdinate i) x / x ^ (2 * k + 2))
  let G : ℝ → ℝ := fun x ↦
    (-1 : ℝ) ^ k * ((centeredLogXi x - evenTaylorPoly k x) / x ^ (2 * k + 2))
  have hp : (1 : ℝ) < (2 * (k : ℝ) + 1) := by
    exact_mod_cast (show 1 < 2 * k + 1 by omega)
  have hterm_int : ∀ i : Complex.UpperHalfZetaZeroIdx,
      ∫ x in Ioi (0 : ℝ), g i x =
        (Real.pi / (2 * (k : ℝ) + 1)) * (zeroOrdinate i) ^ (-(2 * (k : ℝ) + 1)) := fun i ↦ by
    dsimp only [g, scaledSingleZeroRemainder]
    rw [MeasureTheory.integral_const_mul,
      integral_Ioi_singleZeroLog_sub_poly hk (zeroOrdinate_pos i)]
    calc (-1 : ℝ) ^ k * ((-1 : ℝ) ^ k * Real.pi / (2 * (k : ℝ) + 1) *
          (zeroOrdinate i) ^ (-(2 * (k : ℝ) + 1)))
        = ((-1 : ℝ) ^ k * (-1 : ℝ) ^ k) * (Real.pi / (2 * (k : ℝ) + 1)) *
            (zeroOrdinate i) ^ (-(2 * (k : ℝ) + 1)) := by ring
      _ = (Real.pi / (2 * (k : ℝ) + 1)) * (zeroOrdinate i) ^ (-(2 * (k : ℝ) + 1)) := by
          rw [neg_one_pow_mul_self k, one_mul]
  have hsum_int := summable_of_integral_eq_const_mul_rpow hp hterm_int
  have hsum_rem : ∀ x : ℝ, Summable (fun i : Complex.UpperHalfZetaZeroIdx ↦
      scaledSingleZeroRemainder k (zeroOrdinate i) x) := fun x ↦ by
    have hterm_sum : ∀ m ∈ Finset.Icc 1 k,
        Summable (fun i : Complex.UpperHalfZetaZeroIdx ↦
          (-1 : ℝ) ^ (m + 1) * ((zeroOrdinate i) ^ (-(2 * (m : ℝ))) / (m : ℝ)) * x ^ (2 * m)) := by
      intro m hm
      have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
      have hpm : (1 : ℝ) < (2 * (m : ℝ)) := by exact_mod_cast (show 1 < 2 * m by omega)
      have hrew :
          (fun i : Complex.UpperHalfZetaZeroIdx ↦
            (-1 : ℝ) ^ (m + 1) * ((zeroOrdinate i) ^ (-(2 * (m : ℝ))) / (m : ℝ)) * x ^ (2 * m)) =
          fun i : Complex.UpperHalfZetaZeroIdx ↦
            ((-1 : ℝ) ^ (m + 1) * x ^ (2 * m) / (m : ℝ)) *
              (zeroOrdinate i) ^ (-(2 * (m : ℝ))) := by
        ext i
        ring
      rw [hrew]
      exact (summable_zeroOrdinate_rpow hpm).mul_left _
    exact (summable_singleZeroLog x).sub (summable_sum hterm_sum)
  have hg_meas : ∀ i : Complex.UpperHalfZetaZeroIdx, Measurable (g i) := fun i ↦ by
    have hγ := zeroOrdinate_pos i
    have hcont_num : Continuous (fun x : ℝ ↦
        Real.log (1 + x ^ 2 / (zeroOrdinate i) ^ 2) -
          ∑ m ∈ Finset.Icc 1 k,
            (-1 : ℝ) ^ (m + 1) *
              ((zeroOrdinate i) ^ (-(2 * (m : ℝ))) / (m : ℝ)) * x ^ (2 * m)) := by
      fun_prop (disch := intro x; positivity)
    exact measurable_const.mul (hcont_num.measurable.div (measurable_id.pow_const (2 * k + 2)))
  have hG_meas : Measurable G := by
    have hcont_poly : Continuous (evenTaylorPoly k) := by
      rw [show evenTaylorPoly k = fun x : ℝ ↦
          ∑ m ∈ Finset.Icc 1 k,
            (-1 : ℝ) ^ (m + 1) * (secondaryZetaReal (2 * m) / (m : ℝ)) * x ^ (2 * m) from
        funext (evenTaylorPoly_def k)]
      fun_prop
    exact measurable_const.mul
      (((contDiff_centeredLogXi.continuous.sub hcont_poly).measurable).div
        (measurable_id.pow_const _))
  obtain ⟨hG_int, hG_eq_int⟩ := tonelli_tsum_Ioi (g := g) (G := G)
    hg_meas hG_meas
    (fun i x hx ↦ by
      have hx0 : 0 < x := mem_Ioi.mp hx
      have hγ := zeroOrdinate_pos i
      dsimp only [g]
      rw [scaledSingleZeroRemainder_eq_singleZeroRemainder k hγ x, mul_div_assoc']
      exact div_nonneg (nonneg_neg_one_pow_mul_singleZeroRemainder k (div_nonneg hx0.le hγ.le))
        (pow_nonneg hx0.le (2 * k + 2)))
    (fun {x} _ ↦ ((hsum_rem x).div_const _).mul_left _)
    (fun {x} _ ↦ by
      dsimp only [G, g]
      have hsum_x := hsum_rem x
      rw [centeredLogXi_sub_evenTaylorPoly_eq_tsum hRH k x,
        (hsum_x.div_const _).tsum_mul_left]
      simp_rw [div_eq_mul_inv]
      rw [hsum_x.tsum_mul_right])
    (fun i ↦
      (integrableOn_Ioi_scaledSingleZeroRemainder_div hk (zeroOrdinate_pos i)).const_mul _)
    hsum_int
  refine ⟨hG_int, ?_⟩
  rw [hG_eq_int]
  simp_rw [hterm_int]
  rw [(summable_zeroOrdinate_rpow hp).tsum_mul_left, secondaryZetaReal_def]

/-- Integrability of $(L(x) - P_k(x)) / x^{2k+2}$ on $(0, \infty)$ for $k \ge 1$ under RH
(explicit hypothesis form, Theorem 4.1). -/
theorem integrableOn_Ioi_centeredLogXi_sub_evenTaylorPoly_of_rh
    (hRH : RiemannHypothesis) {k : ℕ} (hk : 1 ≤ k) :
    IntegrableOn (fun x ↦ (centeredLogXi x - evenTaylorPoly k x) / x ^ (2 * k + 2)) (Ioi 0) := by
  have hmul :
      IntegrableOn
        (fun x : ℝ ↦ (-1 : ℝ) ^ k *
          ((-1 : ℝ) ^ k * ((centeredLogXi x - evenTaylorPoly k x) / x ^ (2 * k + 2))))
        (Ioi 0) :=
    (tonelli_centeredLogXi_sub_evenTaylorPoly hRH hk).1.const_mul ((-1 : ℝ) ^ k)
  refine hmul.congr_fun (fun x _ ↦ ?_) measurableSet_Ioi
  calc (-1 : ℝ) ^ k * ((-1 : ℝ) ^ k *
        ((centeredLogXi x - evenTaylorPoly k x) / x ^ (2 * k + 2)))
      = ((-1 : ℝ) ^ k * (-1 : ℝ) ^ k) *
          ((centeredLogXi x - evenTaylorPoly k x) / x ^ (2 * k + 2)) := by ring
    _ = (centeredLogXi x - evenTaylorPoly k x) / x ^ (2 * k + 2) := by
        rw [neg_one_pow_mul_self k, one_mul]

/-- Integrability of $(L(x) - P_k(x)) / x^{2k+2}$ on $(0, \infty)$ for $k \ge 1$
(Theorem 4.1, discharging `RiemannHypothesis` via `PaperLib.RiemannZeta.re_eq_half_of_eq_zero`). -/
theorem integrableOn_Ioi_centeredLogXi_sub_evenTaylorPoly {k : ℕ} (hk : 1 ≤ k) :
    IntegrableOn (fun x ↦ (centeredLogXi x - evenTaylorPoly k x) / x ^ (2 * k + 2)) (Ioi 0) :=
  integrableOn_Ioi_centeredLogXi_sub_evenTaylorPoly_of_rh
    PaperLib.RiemannZeta.re_eq_half_of_eq_zero hk

/-- Odd-value Taylor-remainder integral (`\label{eq:remainderintegral}`, Theorem 4.1, explicit RH
hypothesis form):
$Z(2k + 1) = \frac{(-1)^k (2k + 1)}{\pi}
\int_0^\infty \frac{L(x) - P_k(x)}{x^{2k+2}} \, \mathrm{d}x$ for $k \ge 1$. -/
theorem secondaryZetaReal_two_mul_add_one_eq_remainder_integral_of_rh
    (hRH : RiemannHypothesis) {k : ℕ} (hk : 1 ≤ k) :
    secondaryZetaReal (2 * k + 1) =
      (-1 : ℝ) ^ k * (2 * (k : ℝ) + 1) / Real.pi *
        ∫ x in Ioi (0 : ℝ), (centeredLogXi x - evenTaylorPoly k x) / x ^ (2 * k + 2) := by
  have h := (tonelli_centeredLogXi_sub_evenTaylorPoly hRH hk).2
  rw [MeasureTheory.integral_const_mul] at h
  have hpi_ne : Real.pi ≠ 0 := Real.pi_pos.ne'
  have hk_ne : 2 * (k : ℝ) + 1 ≠ 0 := by positivity
  calc secondaryZetaReal (2 * k + 1)
      = ((-1 : ℝ) ^ k * (-1 : ℝ) ^ k) * (2 * (k : ℝ) + 1) / Real.pi *
          ((Real.pi / (2 * (k : ℝ) + 1)) * secondaryZetaReal (2 * k + 1)) := by
        rw [neg_one_pow_mul_self k]
        field_simp [hpi_ne, hk_ne]
    _ = ((-1 : ℝ) ^ k * (-1 : ℝ) ^ k) * (2 * (k : ℝ) + 1) / Real.pi *
          ((-1 : ℝ) ^ k * ∫ x in Ioi (0 : ℝ),
            (centeredLogXi x - evenTaylorPoly k x) / x ^ (2 * k + 2)) := by
        rw [← h]
    _ = (-1 : ℝ) ^ k * (2 * (k : ℝ) + 1) / Real.pi *
          ((-1 : ℝ) ^ k * (-1 : ℝ) ^ k) *
          ∫ x in Ioi (0 : ℝ), (centeredLogXi x - evenTaylorPoly k x) / x ^ (2 * k + 2) := by
        ring
    _ = (-1 : ℝ) ^ k * (2 * (k : ℝ) + 1) / Real.pi *
          ∫ x in Ioi (0 : ℝ), (centeredLogXi x - evenTaylorPoly k x) / x ^ (2 * k + 2) := by
        rw [neg_one_pow_mul_self k, mul_one]

/-- Odd-value Taylor-remainder integral (`\label{eq:remainderintegral}`, Theorem 4.1):
$Z(2k + 1) = \frac{(-1)^k (2k + 1)}{\pi}
\int_0^\infty \frac{L(x) - P_k(x)}{x^{2k+2}} \, \mathrm{d}x$
for every integer $k \ge 1$ (discharging `RiemannHypothesis` via
`PaperLib.RiemannZeta.re_eq_half_of_eq_zero`). -/
theorem secondaryZetaReal_two_mul_add_one_eq_remainder_integral {k : ℕ} (hk : 1 ≤ k) :
    secondaryZetaReal (2 * k + 1) =
      (-1 : ℝ) ^ k * (2 * (k : ℝ) + 1) / Real.pi *
        ∫ x in Ioi (0 : ℝ), (centeredLogXi x - evenTaylorPoly k x) / x ^ (2 * k + 2) :=
  secondaryZetaReal_two_mul_add_one_eq_remainder_integral_of_rh
    PaperLib.RiemannZeta.re_eq_half_of_eq_zero hk

/-! ### 5. Odd-value differential-operator integral -/

private lemma tonelli_annihilatingOp_centeredLogXi_odd
    (hRH : RiemannHypothesis) {k : ℕ} (hk : 1 ≤ k) :
    IntegrableOn
      (fun x : ℝ ↦ (-1 : ℝ) ^ k * (annihilatingOp k centeredLogXi x / x ^ (2 * k + 2)))
      (Ioi 0) ∧
    ∫ x in Ioi (0 : ℝ), (-1 : ℝ) ^ k * (annihilatingOp k centeredLogXi x / x ^ (2 * k + 2)) =
      (Real.pi * ((2 * k - 1).doubleFactorial : ℝ)) * secondaryZetaReal (2 * k + 1) := by
  let g : Complex.UpperHalfZetaZeroIdx → ℝ → ℝ := fun i x ↦
    (-1 : ℝ) ^ k * (annihilatingOp k (singleZeroLog (zeroOrdinate i)) x / x ^ (2 * k + 2))
  let G : ℝ → ℝ := fun x ↦
    (-1 : ℝ) ^ k * (annihilatingOp k centeredLogXi x / x ^ (2 * k + 2))
  have hp : (1 : ℝ) < (2 * (k : ℝ) + 1) := by
    exact_mod_cast (show 1 < 2 * k + 1 by omega)
  have hterm_int : ∀ i : Complex.UpperHalfZetaZeroIdx,
      ∫ x in Ioi (0 : ℝ), g i x =
        (Real.pi * ((2 * k - 1).doubleFactorial : ℝ)) *
          (zeroOrdinate i) ^ (-(2 * (k : ℝ) + 1)) := fun i ↦ by
    dsimp only [g]
    rw [MeasureTheory.integral_const_mul,
      integral_Ioi_annihilatingOp_singleZeroLog_odd hk (zeroOrdinate_pos i)]
    calc (-1 : ℝ) ^ k * ((-1 : ℝ) ^ k * Real.pi * ((2 * k - 1).doubleFactorial : ℝ) *
          (zeroOrdinate i) ^ (-(2 * (k : ℝ) + 1)))
        = ((-1 : ℝ) ^ k * (-1 : ℝ) ^ k) * (Real.pi * ((2 * k - 1).doubleFactorial : ℝ)) *
            (zeroOrdinate i) ^ (-(2 * (k : ℝ) + 1)) := by ring
      _ = (Real.pi * ((2 * k - 1).doubleFactorial : ℝ)) *
            (zeroOrdinate i) ^ (-(2 * (k : ℝ) + 1)) := by
          rw [neg_one_pow_mul_self k, one_mul]
  have hsum_int := summable_of_integral_eq_const_mul_rpow hp hterm_int
  obtain ⟨hG_int, hG_eq_int⟩ := tonelli_tsum_Ioi (g := g) (G := G)
    (fun i ↦ measurable_const.mul
      ((measurable_annihilatingOp_singleZeroLog k (zeroOrdinate_pos i)).div
        (measurable_id.pow_const _)))
    (measurable_const.mul
      ((measurable_annihilatingOp_centeredLogXi k).div (measurable_id.pow_const _)))
    (fun i x hx ↦ by
      have hx0 : 0 < x := mem_Ioi.mp hx
      dsimp only [g]
      rw [annihilatingOp_singleZeroLog k (zeroOrdinate_pos i).ne' x]
      have hrew : (-1 : ℝ) ^ k * ((-1 : ℝ) ^ k * 2 ^ (k + 1) * (k.factorial : ℝ) *
            (x ^ (2 * k + 2) / ((zeroOrdinate i) ^ 2 + x ^ 2) ^ (k + 1)) / x ^ (2 * k + 2)) =
          2 ^ (k + 1) * (k.factorial : ℝ) *
            (x ^ (2 * k + 2) / ((zeroOrdinate i) ^ 2 + x ^ 2) ^ (k + 1)) / x ^ (2 * k + 2) := by
        calc (-1 : ℝ) ^ k * ((-1 : ℝ) ^ k * 2 ^ (k + 1) * (k.factorial : ℝ) *
              (x ^ (2 * k + 2) / ((zeroOrdinate i) ^ 2 + x ^ 2) ^ (k + 1)) / x ^ (2 * k + 2))
            = ((-1 : ℝ) ^ k * (-1 : ℝ) ^ k) * (2 ^ (k + 1) * (k.factorial : ℝ) *
                (x ^ (2 * k + 2) / ((zeroOrdinate i) ^ 2 + x ^ 2) ^ (k + 1)) /
                x ^ (2 * k + 2)) := by
              ring
          _ = 2 ^ (k + 1) * (k.factorial : ℝ) *
                (x ^ (2 * k + 2) / ((zeroOrdinate i) ^ 2 + x ^ 2) ^ (k + 1)) /
                x ^ (2 * k + 2) := by
              rw [neg_one_pow_mul_self k, one_mul]
      rw [hrew]
      positivity)
    (fun {x} _ ↦ ((summable_annihilatingOp_singleZeroLog k x).div_const _).mul_left _)
    (fun {x} _ ↦ by
      dsimp only [G, g]
      have hsum_x := summable_annihilatingOp_singleZeroLog k x
      rw [annihilatingOp_centeredLogXi_eq_tsum_of_rh hRH k x,
        (hsum_x.div_const _).tsum_mul_left]
      simp_rw [div_eq_mul_inv]
      rw [hsum_x.tsum_mul_right])
    (fun i ↦
      (integrableOn_Ioi_annihilatingOp_singleZeroLog_odd hk (zeroOrdinate_pos i)).const_mul _)
    hsum_int
  refine ⟨hG_int, ?_⟩
  rw [hG_eq_int]
  simp_rw [hterm_int]
  rw [(summable_zeroOrdinate_rpow hp).tsum_mul_left, secondaryZetaReal_def]

/-- Integrability of $\mathscr{D}_k L(x) / x^{2k+2}$ on $(0, \infty)$ for $k \ge 1$ under RH
(explicit hypothesis form, Theorem 5.2). -/
theorem integrableOn_Ioi_annihilatingOp_centeredLogXi_odd_of_rh
    (hRH : RiemannHypothesis) {k : ℕ} (hk : 1 ≤ k) :
    IntegrableOn (fun x ↦ annihilatingOp k centeredLogXi x / x ^ (2 * k + 2)) (Ioi 0) := by
  have hmul :
      IntegrableOn
        (fun x : ℝ ↦ (-1 : ℝ) ^ k *
          ((-1 : ℝ) ^ k * (annihilatingOp k centeredLogXi x / x ^ (2 * k + 2))))
        (Ioi 0) :=
    (tonelli_annihilatingOp_centeredLogXi_odd hRH hk).1.const_mul ((-1 : ℝ) ^ k)
  refine hmul.congr_fun (fun x _ ↦ ?_) measurableSet_Ioi
  calc (-1 : ℝ) ^ k * ((-1 : ℝ) ^ k * (annihilatingOp k centeredLogXi x / x ^ (2 * k + 2)))
      = ((-1 : ℝ) ^ k * (-1 : ℝ) ^ k) *
          (annihilatingOp k centeredLogXi x / x ^ (2 * k + 2)) := by ring
    _ = annihilatingOp k centeredLogXi x / x ^ (2 * k + 2) := by
        rw [neg_one_pow_mul_self k, one_mul]

/-- Integrability of $\mathscr{D}_k L(x) / x^{2k+2}$ on $(0, \infty)$ for $k \ge 1$
(Theorem 5.2, discharging `RiemannHypothesis` via `PaperLib.RiemannZeta.re_eq_half_of_eq_zero`). -/
theorem integrableOn_Ioi_annihilatingOp_centeredLogXi_odd {k : ℕ} (hk : 1 ≤ k) :
    IntegrableOn (fun x ↦ annihilatingOp k centeredLogXi x / x ^ (2 * k + 2)) (Ioi 0) :=
  integrableOn_Ioi_annihilatingOp_centeredLogXi_odd_of_rh
    PaperLib.RiemannZeta.re_eq_half_of_eq_zero hk

/-- Odd-value differential-operator integral (`\label{eq:mainoperatorintegral}`, Theorem 5.2,
explicit RH hypothesis form):
$Z(2k + 1) = \frac{(-1)^k}{\pi (2k - 1)!!}
\int_0^\infty \frac{\mathscr{D}_k L(x)}{x^{2k+2}} \, \mathrm{d}x$ for $k \ge 1$. -/
theorem secondaryZetaReal_two_mul_add_one_eq_integral_annihilatingOp_of_rh
    (hRH : RiemannHypothesis) {k : ℕ} (hk : 1 ≤ k) :
    secondaryZetaReal (2 * k + 1) =
      (-1 : ℝ) ^ k / (Real.pi * ((2 * k - 1).doubleFactorial : ℝ)) *
        ∫ x in Ioi (0 : ℝ), annihilatingOp k centeredLogXi x / x ^ (2 * k + 2) := by
  have h := (tonelli_annihilatingOp_centeredLogXi_odd hRH hk).2
  rw [MeasureTheory.integral_const_mul] at h
  have hpi_ne : Real.pi ≠ 0 := Real.pi_pos.ne'
  have hdfac_ne : (((2 * k - 1).doubleFactorial : ℕ) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.doubleFactorial_pos _).ne'
  calc secondaryZetaReal (2 * k + 1)
      = ((-1 : ℝ) ^ k * (-1 : ℝ) ^ k) / (Real.pi * ((2 * k - 1).doubleFactorial : ℝ)) *
          ((Real.pi * ((2 * k - 1).doubleFactorial : ℝ)) * secondaryZetaReal (2 * k + 1)) := by
        rw [neg_one_pow_mul_self k]
        field_simp [hpi_ne, hdfac_ne]
    _ = ((-1 : ℝ) ^ k * (-1 : ℝ) ^ k) / (Real.pi * ((2 * k - 1).doubleFactorial : ℝ)) *
          ((-1 : ℝ) ^ k * ∫ x in Ioi (0 : ℝ),
            annihilatingOp k centeredLogXi x / x ^ (2 * k + 2)) := by
        rw [← h]
    _ = (-1 : ℝ) ^ k / (Real.pi * ((2 * k - 1).doubleFactorial : ℝ)) *
          ((-1 : ℝ) ^ k * (-1 : ℝ) ^ k) *
          ∫ x in Ioi (0 : ℝ), annihilatingOp k centeredLogXi x / x ^ (2 * k + 2) := by
        ring
    _ = (-1 : ℝ) ^ k / (Real.pi * ((2 * k - 1).doubleFactorial : ℝ)) *
          ∫ x in Ioi (0 : ℝ), annihilatingOp k centeredLogXi x / x ^ (2 * k + 2) := by
        rw [neg_one_pow_mul_self k, mul_one]

/-- Odd-value differential-operator integral (`\label{eq:mainoperatorintegral}`, Theorem 5.2):
$Z(2k + 1) = \frac{(-1)^k}{\pi (2k - 1)!!}
\int_0^\infty \frac{\mathscr{D}_k L(x)}{x^{2k+2}} \, \mathrm{d}x$
for every integer $k \ge 1$ (discharging `RiemannHypothesis` via
`PaperLib.RiemannZeta.re_eq_half_of_eq_zero`). -/
theorem secondaryZetaReal_two_mul_add_one_eq_integral_annihilatingOp {k : ℕ} (hk : 1 ≤ k) :
    secondaryZetaReal (2 * k + 1) =
      (-1 : ℝ) ^ k / (Real.pi * ((2 * k - 1).doubleFactorial : ℝ)) *
        ∫ x in Ioi (0 : ℝ), annihilatingOp k centeredLogXi x / x ^ (2 * k + 2) :=
  secondaryZetaReal_two_mul_add_one_eq_integral_annihilatingOp_of_rh
    PaperLib.RiemannZeta.re_eq_half_of_eq_zero hk

/-! ### 6. Direct integral-ratio limit -/

/-- Direct integral-ratio limit recovering the first positive zero ordinate $\gamma_1$ under RH
(explicit hypothesis form, Section 7):
$$\lim_{k \to \infty} \sqrt{\pi} \, \frac{\Gamma(k + \tfrac{1}{2})}{\Gamma(k)}
\frac{\int_0^\infty \mathscr{D}_k L(x) / x^{2k+1} \, \mathrm{d}x}
     {\int_0^\infty \mathscr{D}_k L(x) / x^{2k+2} \, \mathrm{d}x} = \gamma_1.$$ -/
theorem tendsto_annihilatingOp_integral_ratio_of_rh (hRH : RiemannHypothesis) :
    Tendsto (fun k : ℕ ↦
      Real.sqrt Real.pi * (Real.Gamma ((k : ℝ) + 1 / 2) / Real.Gamma (k : ℝ)) *
        ((∫ x in Ioi (0 : ℝ), annihilatingOp k centeredLogXi x / x ^ (2 * k + 1)) /
          (∫ x in Ioi (0 : ℝ), annihilatingOp k centeredLogXi x / x ^ (2 * k + 2))))
      atTop (𝓝 firstZeroOrdinate) := by
  refine (tendsto_secondaryZetaReal_even_odd_ratio_of_rh hRH).congr' ?_
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with k hk
  have hZ_even := secondaryZetaReal_two_mul_eq_integral_annihilatingOp_of_rh hRH hk
  have hZ_odd := secondaryZetaReal_two_mul_add_one_eq_integral_annihilatingOp_of_rh hRH hk
  have hZ_odd_ne : secondaryZetaReal (2 * k + 1) ≠ 0 :=
    (secondaryZetaReal_pos_of_rh hRH (by exact_mod_cast (show 1 < 2 * k + 1 by omega))).ne'
  have hI_odd_ne :
      (∫ x in Ioi (0 : ℝ), annihilatingOp k centeredLogXi x / x ^ (2 * k + 2)) ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hZ_odd
    exact hZ_odd_ne hZ_odd
  have hsign_ne : (-1 : ℝ) ^ k ≠ 0 := pow_ne_zero k (by norm_num)
  have h2_ne : (2 : ℝ) ^ k ≠ 0 := pow_ne_zero k two_ne_zero
  have hfac_ne : (((k - 1).factorial : ℕ) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (k - 1))
  have hpi_ne : Real.pi ≠ 0 := Real.pi_pos.ne'
  have hdfac_ne : (((2 * k - 1).doubleFactorial : ℕ) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.doubleFactorial_pos _).ne'
  rw [hZ_even, hZ_odd]
  have hratio :
      ((-1 : ℝ) ^ k / (2 ^ k * ((k - 1).factorial : ℝ)) *
          ∫ x in Ioi (0 : ℝ), annihilatingOp k centeredLogXi x / x ^ (2 * k + 1)) /
        ((-1 : ℝ) ^ k / (Real.pi * ((2 * k - 1).doubleFactorial : ℝ)) *
          ∫ x in Ioi (0 : ℝ), annihilatingOp k centeredLogXi x / x ^ (2 * k + 2)) =
      (Real.pi * ((2 * k - 1).doubleFactorial : ℝ) / (2 ^ k * ((k - 1).factorial : ℝ))) *
        ((∫ x in Ioi (0 : ℝ), annihilatingOp k centeredLogXi x / x ^ (2 * k + 1)) /
          (∫ x in Ioi (0 : ℝ), annihilatingOp k centeredLogXi x / x ^ (2 * k + 2))) := by
    field_simp [hsign_ne, h2_ne, hfac_ne, hpi_ne, hdfac_ne, hI_odd_ne]
  rw [hratio, pi_mul_doubleFactorial_div_eq_gamma_ratio hk]
  ring

/-- Direct integral-ratio limit recovering the first positive zero ordinate $\gamma_1$
(`\label{eq:gamma1integralratio}`, Section 7, discharging `RiemannHypothesis` via
`PaperLib.RiemannZeta.re_eq_half_of_eq_zero`):
$$\lim_{k \to \infty} \sqrt{\pi} \, \frac{\Gamma(k + \tfrac{1}{2})}{\Gamma(k)}
\frac{\int_0^\infty \mathscr{D}_k L(x) / x^{2k+1} \, \mathrm{d}x}
     {\int_0^\infty \mathscr{D}_k L(x) / x^{2k+2} \, \mathrm{d}x} = \gamma_1.$$ -/
theorem tendsto_annihilatingOp_integral_ratio :
    Tendsto (fun k : ℕ ↦
      Real.sqrt Real.pi * (Real.Gamma ((k : ℝ) + 1 / 2) / Real.Gamma (k : ℝ)) *
        ((∫ x in Ioi (0 : ℝ), annihilatingOp k centeredLogXi x / x ^ (2 * k + 1)) /
          (∫ x in Ioi (0 : ℝ), annihilatingOp k centeredLogXi x / x ^ (2 * k + 2))))
      atTop (𝓝 firstZeroOrdinate) :=
  tendsto_annihilatingOp_integral_ratio_of_rh PaperLib.RiemannZeta.re_eq_half_of_eq_zero

end Papers.arxiv_2610_19175
