module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rupert L. Frank, Paata Ivanisvili, "A
   counterexample to the Kato conjecture for positive commutators", arXiv:2608.07805 (v1),
   https://arxiv.org/abs/2608.07805. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# The Coefficient Sequence $b_n = \frac{\ln n}{n^2 - 1}$ and Tail Bounds

This module formalizes the sequence $b_1 = 1/2$, $b_n = \ln n / (n^2 - 1)$ ($n \ge 2$) and its
first differences $\Delta_n = b_n - b_{n+1}$, proving monotonicity and convexity of
$x \mapsto \ln x / (x^2 - 1)$ on $[3, \infty)$, the telescoping tail bound
$\sum_{n=1}^\infty \Delta_n^2 \le \Delta_1^2 + \Delta_2^2 + \Delta_3 b_3$, and explicit rational
upper bounds from Section 4 of Rupert L. Frank and Paata Ivanisvili, *A counterexample to the
Kato conjecture for positive commutators* (`arXiv:2608.07805v1`).

## Main declarations

* `Papers.«arxiv-2608.07805».katoB`, `Papers.«arxiv-2608.07805».katoDelta`: the sequence $b_n$ and
  its forward differences $\Delta_n = b_n - b_{n+1}$.
* `Papers.«arxiv-2608.07805».katoB_antitone_from_three`,
  `Papers.«arxiv-2608.07805».katoDelta_antitone`: antitonicity of $b_n$ and $\Delta_n$ for
  $n \ge 3$.
* `Papers.«arxiv-2608.07805».hasSum_katoDelta_from_three`,
  `Papers.«arxiv-2608.07805».tsum_katoDelta_sq_le`: telescoping tail sum and quadratic estimate
  $\sum_{n=1}^\infty \Delta_n^2 \le \Delta_1^2 + \Delta_2^2 + \Delta_3 b_3$.
* `Papers.«arxiv-2608.07805».katoDelta_one_lt`, `Papers.«arxiv-2608.07805».katoDelta_two_lt`,
  `Papers.«arxiv-2608.07805».katoDelta_three_lt`, `Papers.«arxiv-2608.07805».katoB_three_lt`:
  explicit rational upper bounds.

## Source correspondence

Corresponds to `main_v4.tex` (`arXiv:2608.07805v1`), Section 4
(lines 841--848, 907--956).

-/

public section

noncomputable section

namespace Papers.arxiv_2608_07805

/-! ### Sequence $b_n = \frac{\ln n}{n^2 - 1}$, convexity, and $\sum \Delta_n^2$ tail bound -/

section KatoBSequence

/-- The coefficient sequence $b_1 = 1/2$ and $b_n = \ln n / (n^2 - 1)$ for $n \ge 2$ (with
$b_0 = 1/2$). -/
def katoB (n : ℕ) : ℝ :=
  if n ≤ 1 then 1 / 2 else Real.log n / ((n : ℝ) ^ 2 - 1)

/-- Definitional characterization of `katoB`. -/
theorem katoB_def (n : ℕ) :
    katoB n = if n ≤ 1 then 1 / 2 else Real.log n / ((n : ℝ) ^ 2 - 1) := by
  rw [katoB]

/-- Exact values of `katoB` at `1` and for `n ≥ 2`. -/
@[simp]
theorem katoB_one : katoB 1 = 1 / 2 := by
  rw [katoB_def]; simp

/-- Formula for `katoB n` when `2 ≤ n`. -/
theorem katoB_of_two_le {n : ℕ} (hn : 2 ≤ n) :
    katoB n = Real.log n / ((n : ℝ) ^ 2 - 1) := by
  rw [katoB_def]
  simp [show ¬n ≤ 1 by omega]

/-- First differences $\Delta_n = b_n - b_{n+1}$. -/
def katoDelta (n : ℕ) : ℝ :=
  katoB n - katoB (n + 1)

/-- Definitional characterization of `katoDelta`. -/
theorem katoDelta_def (n : ℕ) : katoDelta n = katoB n - katoB (n + 1) := by
  rw [katoDelta]

private def katoBReal (x : ℝ) : ℝ :=
  Real.log x / (x ^ 2 - 1)

private def katoBRealDeriv (x : ℝ) : ℝ :=
  (x ^ 2 - 1 - 2 * x ^ 2 * Real.log x) / (x * (x ^ 2 - 1) ^ 2)

private def katoBRealSecondDeriv (x : ℝ) : ℝ :=
  (6 * x ^ 4 * Real.log x - 5 * x ^ 4 + 2 * x ^ 2 * Real.log x + 6 * x ^ 2 - 1) /
    (x ^ 2 * (x ^ 2 - 1) ^ 3)

private lemma hasDerivAt_katoBReal {x : ℝ} (hx : 1 < x) :
    HasDerivAt katoBReal (katoBRealDeriv x) x := by
  have hx0 : x ≠ 0 := (zero_lt_one.trans hx).ne'
  have hden : x ^ 2 - 1 ≠ 0 := by nlinarith
  have hd_num : HasDerivAt Real.log x⁻¹ x := Real.hasDerivAt_log hx0
  have hd_den : HasDerivAt (fun u : ℝ ↦ u ^ 2 - 1) (2 * x) x := by
    simpa using (hasDerivAt_pow 2 x).sub_const 1
  refine (hd_num.div hd_den hden).congr_deriv ?_
  dsimp only [katoBRealDeriv]
  field_simp [hx0, hden]

private lemma hasDerivAt_katoBRealDeriv {x : ℝ} (hx : 1 < x) :
    HasDerivAt katoBRealDeriv (katoBRealSecondDeriv x) x := by
  have hx0 : x ≠ 0 := (zero_lt_one.trans hx).ne'
  have hden1 : x ^ 2 - 1 ≠ 0 := by nlinarith
  have hden : x * (x ^ 2 - 1) ^ 2 ≠ 0 := mul_ne_zero hx0 (pow_ne_zero 2 hden1)
  have hd_num : HasDerivAt (fun u : ℝ ↦ u ^ 2 - 1 - 2 * u ^ 2 * Real.log u)
      (2 * x - (4 * x * Real.log x + 2 * x ^ 2 * x⁻¹)) x := by
    have h1 : HasDerivAt (fun u : ℝ ↦ u ^ 2 - 1) (2 * x) x := by
      simpa using (hasDerivAt_pow 2 x).sub_const 1
    have h2 : HasDerivAt (fun u : ℝ ↦ (2 * u ^ 2) * Real.log u)
        (4 * x * Real.log x + 2 * x ^ 2 * x⁻¹) x := by
      have hpow := (hasDerivAt_pow 2 x).const_mul (2 : ℝ)
      have hmul := hpow.mul (Real.hasDerivAt_log hx0)
      refine hmul.congr_deriv ?_
      simp only [Nat.cast_ofNat]
      ring
    exact h1.sub h2
  have hd_den : HasDerivAt (fun u : ℝ ↦ u * (u ^ 2 - 1) ^ 2)
      (1 * (x ^ 2 - 1) ^ 2 + x * (2 * (x ^ 2 - 1) * (2 * x))) x := by
    have h1 : HasDerivAt (fun u : ℝ ↦ (u ^ 2 - 1) ^ 2) (2 * (x ^ 2 - 1) * (2 * x)) x := by
      have hsq := ((hasDerivAt_pow 2 x).sub_const 1).pow 2
      refine hsq.congr_deriv ?_
      simp only [Nat.cast_ofNat]
      ring
    exact (hasDerivAt_id x).mul h1
  refine (hd_num.div hd_den hden).congr_deriv ?_
  dsimp only [katoBRealSecondDeriv]
  field_simp [hx0, hden1]
  ring

private lemma one_lt_log_three : (1 : ℝ) < Real.log 3 := by
  rw [← Real.log_exp 1]
  exact Real.log_lt_log (Real.exp_pos 1) Real.exp_one_lt_three

private lemma katoBRealDeriv_neg {x : ℝ} (hx : 3 ≤ x) : katoBRealDeriv x < 0 := by
  have hx1 : 1 < x := by linarith
  have hlog : 1 < Real.log x := one_lt_log_three.trans_le (Real.log_le_log (by norm_num) hx)
  have hnum : x ^ 2 - 1 - 2 * x ^ 2 * Real.log x < 0 := by
    have hmul : 2 * x ^ 2 * 1 < 2 * x ^ 2 * Real.log x :=
      mul_lt_mul_of_pos_left hlog (by positivity)
    nlinarith
  have hden : 0 < x * (x ^ 2 - 1) ^ 2 := mul_pos (by linarith) (pow_pos (by nlinarith) 2)
  exact div_neg_of_neg_of_pos hnum hden

private lemma katoBRealSecondDeriv_pos {x : ℝ} (hx : 3 ≤ x) :
    0 < katoBRealSecondDeriv x := by
  have hlog : 1 < Real.log x := one_lt_log_three.trans_le (Real.log_le_log (by norm_num) hx)
  have h1 : 6 * x ^ 4 * 1 ≤ 6 * x ^ 4 * Real.log x :=
    mul_le_mul_of_nonneg_left hlog.le (by positivity)
  have h2 : 2 * x ^ 2 * 1 ≤ 2 * x ^ 2 * Real.log x :=
    mul_le_mul_of_nonneg_left hlog.le (by positivity)
  have hnum : 0 < 6 * x ^ 4 * Real.log x - 5 * x ^ 4 + 2 * x ^ 2 * Real.log x + 6 * x ^ 2 - 1 := by
    nlinarith
  have hden : 0 < x ^ 2 * (x ^ 2 - 1) ^ 3 :=
    mul_pos (by positivity) (pow_pos (by nlinarith) 3)
  exact div_pos hnum hden

private lemma antitoneOn_katoBReal : AntitoneOn katoBReal (Set.Ici (3 : ℝ)) := by
  refine antitoneOn_of_deriv_nonpos (convex_Ici 3)
    (fun x hx ↦
      ((hasDerivAt_katoBReal (by linarith [Set.mem_Ici.1 hx])).continuousAt).continuousWithinAt)
    (fun x hx ↦ by
      rw [interior_Ici] at hx
      exact (hasDerivAt_katoBReal
        (by linarith [Set.mem_Ioi.1 hx])).differentiableAt.differentiableWithinAt)
    fun x hx ↦ ?_
  rw [interior_Ici] at hx
  have hx1 : 1 < x := by linarith [Set.mem_Ioi.1 hx]
  rw [(hasDerivAt_katoBReal hx1).deriv]
  exact (katoBRealDeriv_neg (Set.mem_Ioi.1 hx).le).le

private lemma convexOn_katoBReal : ConvexOn ℝ (Set.Ici (3 : ℝ)) katoBReal := by
  have hderiv_eq : Set.EqOn (deriv katoBReal) katoBRealDeriv (Set.Ioi 3) := fun y hy ↦
    (hasDerivAt_katoBReal (by linarith [Set.mem_Ioi.1 hy])).deriv
  refine convexOn_of_deriv2_nonneg (convex_Ici 3)
    (fun x hx ↦
      ((hasDerivAt_katoBReal (by linarith [Set.mem_Ici.1 hx])).continuousAt).continuousWithinAt)
    (fun x hx ↦ by
      rw [interior_Ici] at hx
      exact (hasDerivAt_katoBReal
        (by linarith [Set.mem_Ioi.1 hx])).differentiableAt.differentiableWithinAt)
    (fun x hx ↦ by
      rw [interior_Ici] at hx
      have hx1 : 1 < x := by linarith [Set.mem_Ioi.1 hx]
      have hd2 : HasDerivAt (deriv katoBReal) (katoBRealSecondDeriv x) x :=
        (hasDerivAt_katoBRealDeriv hx1).congr_of_eventuallyEq
          (hderiv_eq.eventuallyEq_of_mem (isOpen_Ioi.mem_nhds hx))
      exact hd2.differentiableAt.differentiableWithinAt)
    fun x hx ↦ ?_
  rw [interior_Ici] at hx
  have hx1 : 1 < x := by linarith [Set.mem_Ioi.1 hx]
  have hd2 : HasDerivAt (deriv katoBReal) (katoBRealSecondDeriv x) x :=
    (hasDerivAt_katoBRealDeriv hx1).congr_of_eventuallyEq
      (hderiv_eq.eventuallyEq_of_mem (isOpen_Ioi.mem_nhds hx))
  rw [Function.iterate_succ, Function.iterate_one, Function.comp_apply, hd2.deriv]
  exact (katoBRealSecondDeriv_pos (Set.mem_Ioi.1 hx).le).le

/-- Nonnegativity of `katoB n` for all `n`. -/
theorem katoB_nonneg (n : ℕ) : 0 ≤ katoB n := by
  by_cases hn : n ≤ 1
  · rw [katoB_def]; simp [hn]
  · have hn2 : 2 ≤ n := by omega
    rw [katoB_of_two_le hn2]
    have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
    have hlog : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg hn_ge1
    have hden : 0 < (n : ℝ) ^ 2 - 1 := by
      have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
      nlinarith
    exact div_nonneg hlog hden.le

/-- Monotonicity of $b_n$ for $n \ge 3$ and positivity of $\Delta_n$ for $n \ge 1$. -/
theorem katoB_antitone_from_three {m n : ℕ} (hm : 3 ≤ m) (hmn : m ≤ n) :
    katoB n ≤ katoB m := by
  have hm2 : 2 ≤ m := by omega
  have hn2 : 2 ≤ n := by omega
  rw [katoB_of_two_le hm2, katoB_of_two_le hn2]
  exact antitoneOn_katoBReal (show (3 : ℝ) ≤ m by exact_mod_cast hm)
    (show (3 : ℝ) ≤ n by exact_mod_cast (hm.trans hmn)) (by exact_mod_cast hmn)

/-- `katoDelta` is antitone on `{n | 3 ≤ n}`: $\Delta_{n+1} \le \Delta_n$ for all $n \ge 3$. -/
theorem katoDelta_antitone {n : ℕ} (hn : 3 ≤ n) :
    katoDelta (n + 1) ≤ katoDelta n := by
  rw [katoDelta_def, katoDelta_def, katoB_of_two_le (by omega), katoB_of_two_le (by omega),
    katoB_of_two_le (by omega)]
  have hx1 : (n : ℝ) ∈ Set.Ici (3 : ℝ) := Set.mem_Ici.2 (by exact_mod_cast hn)
  have hx2 : ((n + 2 : ℕ) : ℝ) ∈ Set.Ici (3 : ℝ) :=
    Set.mem_Ici.2 (by exact_mod_cast (by omega : 3 ≤ n + 2))
  have hmid : (1 / 2 : ℝ) • (n : ℝ) + (1 / 2 : ℝ) • ((n + 2 : ℕ) : ℝ) = ((n + 1 : ℕ) : ℝ) := by
    push_cast; ring
  have hconv := convexOn_katoBReal.2 hx1 hx2 (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  rw [hmid, smul_eq_mul, smul_eq_mul] at hconv
  change katoBReal ((n + 1 : ℕ) : ℝ) ≤
      (1 / 2 : ℝ) * katoBReal (n : ℝ) + (1 / 2 : ℝ) * katoBReal ((n + 2 : ℕ) : ℝ) at hconv
  simp only [katoBReal, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat] at hconv
  rw [show ((n + 1 + 1 : ℕ) : ℝ) = (n : ℝ) + 2 by push_cast; ring,
    show ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 by push_cast; ring]
  linarith

/-- Nonnegativity of `katoDelta n` for all `n ≥ 1`. -/
theorem katoDelta_nonneg {n : ℕ} (hn : 1 ≤ n) : 0 ≤ katoDelta n := by
  rcases eq_or_lt_of_le hn with rfl | hn2
  · rw [katoDelta_def, katoB_one, katoB_of_two_le le_rfl]
    have hlog := Real.log_two_lt_d9
    norm_num at hlog ⊢
    linarith
  · rcases eq_or_lt_of_le (by omega : 2 ≤ n) with rfl | hn3
    · rw [katoDelta_def, katoB_of_two_le le_rfl, katoB_of_two_le (by omega)]
      have h2 := Real.log_two_gt_d9
      have h3 := Real.log_three_lt_d9
      norm_num at h2 h3 ⊢
      linarith
    · rw [katoDelta_def]
      exact sub_nonneg.2 (katoB_antitone_from_three (by omega) (Nat.le_succ n))

/-- Upper bound $b_n \le \ln n / (n^2 - 1) \to 0$ as $n \to \infty$. -/
private lemma tendsto_katoB_zero : Filter.Tendsto katoB Filter.atTop (nhds 0) := by
  have hlim : Filter.Tendsto (fun n : ℕ ↦ Real.log n / ((n : ℝ) ^ 2 - 1))
      Filter.atTop (nhds 0) := by
    have hsub : ∀ᶠ n : ℕ in Filter.atTop,
        Real.log n / ((n : ℝ) ^ 2 - 1) ≤ (n : ℝ) / ((n : ℝ) ^ 2 / 2) := by
      filter_upwards [Filter.eventually_ge_atTop 2] with n hn
      have hn_r : (2 : ℝ) ≤ n := by exact_mod_cast hn
      have hlog_le : Real.log n ≤ n :=
        (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith)
      have hden_le : (n : ℝ) ^ 2 / 2 ≤ (n : ℝ) ^ 2 - 1 := by nlinarith
      have hpos : (0 : ℝ) < (n : ℝ) ^ 2 / 2 := by positivity
      exact div_le_div₀ (by linarith) hlog_le hpos hden_le
    have h0 : Filter.Tendsto (fun n : ℕ ↦ (n : ℝ) / ((n : ℝ) ^ 2 / 2)) Filter.atTop (nhds 0) := by
      have heq : (fun n : ℕ ↦ (n : ℝ) / ((n : ℝ) ^ 2 / 2)) =ᶠ[Filter.atTop]
          fun n : ℕ ↦ 2 / (n : ℝ) := by
        filter_upwards [Filter.eventually_ge_atTop 1] with n hn
        have hn0 : (n : ℝ) ≠ 0 := by positivity
        field_simp [hn0]
      rw [Filter.tendsto_congr' heq]
      exact tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h0
      (by
        filter_upwards [Filter.eventually_ge_atTop 2] with n hn
        have hn_r : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
        have hden : 0 < (n : ℝ) ^ 2 - 1 := by
          have : (2 : ℝ) ≤ n := by exact_mod_cast hn
          nlinarith
        exact div_nonneg (Real.log_nonneg hn_r) hden.le) hsub
  refine hlim.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 2] with n hn
  exact (katoB_of_two_le hn).symm

/-- Summability of the telescoping tail `fun m ↦ katoDelta (m + 3)` with sum `katoB 3`. -/
theorem hasSum_katoDelta_from_three :
    HasSum (fun m : ℕ ↦ katoDelta (m + 3)) (katoB 3) := by
  have hteles : ∀ N : ℕ, ∑ m ∈ Finset.range N, katoDelta (m + 3) = katoB 3 - katoB (N + 3) := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
        rw [Finset.sum_range_succ, ih, katoDelta_def]
        ring
  rw [hasSum_iff_tendsto_nat_of_nonneg (fun m ↦ katoDelta_nonneg (by omega))]
  simp_rw [hteles]
  have hshift := tendsto_katoB_zero.comp (Filter.tendsto_add_atTop_nat 3)
  simpa using tendsto_const_nhds.sub hshift

/-- Monotonicity-telescoping bound:
$\sum_{n=1}^\infty \Delta_n^2 \le \Delta_1^2 + \Delta_2^2 + \Delta_3 b_3$. -/
theorem tsum_katoDelta_sq_le :
    Summable (fun n : ℕ ↦ katoDelta (n + 1) ^ 2) ∧
      ∑' n : ℕ, katoDelta (n + 1) ^ 2 ≤
        katoDelta 1 ^ 2 + katoDelta 2 ^ 2 + katoDelta 3 * katoB 3 := by
  have htail_le : ∀ m : ℕ, katoDelta (m + 3) ^ 2 ≤ katoDelta 3 * katoDelta (m + 3) := fun m ↦ by
    have hmono : katoDelta (m + 3) ≤ katoDelta 3 := by
      induction m with
      | zero => exact le_rfl
      | succ m ih =>
          calc katoDelta (m + 1 + 3) = katoDelta ((m + 3) + 1) := by ring_nf
            _ ≤ katoDelta (m + 3) := katoDelta_antitone (by omega)
            _ ≤ katoDelta 3 := ih
    rw [sq]
    exact mul_le_mul_of_nonneg_right hmono (katoDelta_nonneg (by omega))
  have htail_sum : Summable (fun m : ℕ ↦ katoDelta (m + 3) ^ 2) :=
    Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) htail_le
      (hasSum_katoDelta_from_three.summable.mul_left _)
  have htail_tsum : ∑' m : ℕ, katoDelta (m + 3) ^ 2 ≤ katoDelta 3 * katoB 3 := by
    calc ∑' m : ℕ, katoDelta (m + 3) ^ 2
        ≤ ∑' m : ℕ, katoDelta 3 * katoDelta (m + 3) :=
          htail_sum.tsum_le_tsum htail_le (hasSum_katoDelta_from_three.summable.mul_left _)
      _ = katoDelta 3 * ∑' m : ℕ, katoDelta (m + 3) := tsum_mul_left
      _ = katoDelta 3 * katoB 3 := by rw [hasSum_katoDelta_from_three.tsum_eq]
  have hfull : Summable (fun n : ℕ ↦ katoDelta (n + 1) ^ 2) :=
    (summable_nat_add_iff 2).1 (by simpa [Nat.add_assoc] using htail_sum)
  have hsplit := hfull.sum_add_tsum_nat_add 2
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add] at hsplit
  have hsplit' : katoDelta 1 ^ 2 + katoDelta 2 ^ 2 + ∑' m : ℕ, katoDelta (m + 3) ^ 2 =
      ∑' n : ℕ, katoDelta (n + 1) ^ 2 := by
    simpa [add_assoc] using hsplit
  refine ⟨hfull, ?_⟩
  linarith

/-- Rational upper bound $\Delta_1 < 0.268951$. -/
theorem katoDelta_one_lt : katoDelta 1 < (0.268951 : ℝ) := by
  rw [katoDelta_def, katoB_one, katoB_of_two_le le_rfl]
  have h2 := Real.log_two_gt_d9
  norm_num at h2 ⊢
  linarith

/-- Rational upper bound $\Delta_2 < 0.093723$. -/
theorem katoDelta_two_lt : katoDelta 2 < (0.093723 : ℝ) := by
  rw [katoDelta_def, katoB_of_two_le le_rfl, katoB_of_two_le (by omega)]
  have h2 := Real.log_two_lt_d9
  have h3 := Real.log_three_gt_d9
  norm_num at h2 h3 ⊢
  linarith

/-- Rational upper bound $\Delta_3 < 0.044908$. -/
theorem katoDelta_three_lt : katoDelta 3 < (0.044908 : ℝ) := by
  rw [katoDelta_def, katoB_of_two_le (by omega), katoB_of_two_le (by omega)]
  have h2 := Real.log_two_gt_d9
  have h3 := Real.log_three_lt_d9
  have h4 : Real.log ((4 : ℕ) : ℝ) = 2 * Real.log 2 := by
    simpa using Real.log_four_eq
  rw [show ((3 + 1 : ℕ) : ℝ) = ((4 : ℕ) : ℝ) by norm_num, h4]
  norm_num at h2 h3 ⊢
  linarith

/-- Rational upper bound $b_3 < 0.137327$. -/
theorem katoB_three_lt : katoB 3 < (0.137327 : ℝ) := by
  rw [katoB_of_two_le (by omega)]
  have h3 := Real.log_three_lt_d9
  norm_num at h3 ⊢
  linarith

end KatoBSequence

end Papers.arxiv_2608_07805
