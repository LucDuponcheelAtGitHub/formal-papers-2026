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

public import PaperLib.Optimization.FirstOrder.AdaptiveStepsize
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.MeanInequalities

/-!
# Supporting Scalar and Logarithmic Inequalities for OptMuon

Formalization of the supporting summation and logarithmic inequalities from Appendix A.2 of
Ganzhao Yuan, *OptMuon: Closed-Loop Orthogonalized Momentum Methods for Stochastic Optimization
with Zero-Noise Optimality* (`arXiv:2606.08783`, v1).

## Main declarations

* `Papers.arxiv_2606_08783.sum_Icc_div_one_add_le_log`: logarithmic self-normalized sum bound.
* `Papers.arxiv_2606_08783.sum_Icc_div_one_add_rpow_le`: power self-normalized sum bound.
* `Papers.arxiv_2606_08783.sum_Icc_mul_sub_sq_eq`: summation-by-parts identity for squared terms.
* `Papers.arxiv_2606_08783.sum_Icc_mul_sub_le_mul_of_bdd`,
  `Papers.arxiv_2606_08783.sum_Icc_mul_sub_le_mul_sup`: summation-by-parts upper bounds.
* `Papers.arxiv_2606_08783.le_two_mul_log_exp_add_of_le_log`: self-referential logarithmic bound.
* `Papers.arxiv_2606_08783.log_one_add_mul_le_log_mul_log`: logarithmic product bound
  $\ln(1+ab)\le \ln(e+a)\ln(e+b)$.
* `Papers.arxiv_2606_08783.log_add_rpow_four_thirds_le`:
  $\ln(a + b^{4/3}) \le \frac{4}{3}\ln(a+b)$ for $a \ge 1, b \ge 0$.
* `Papers.arxiv_2606_08783.log_exp_add_log_mul_le`: $\ln(e + \ln(e+T)T) \le 2\ln(e+T)$.

## Source correspondence

* `lemma:adaptive:important` (`main.tex:883-895`): `sum_Icc_div_one_add_le_log`,
  `sum_Icc_div_one_add_rpow_le`.
* `lemma:diff` (`main.tex:898-908`): `sum_Icc_mul_sub_sq_eq`.
* `lemma:sum:by:parts` (`main.tex:911-925`): `sum_Icc_mul_sub_le_mul_of_bdd`,
  `sum_Icc_mul_sub_le_mul_sup`.
* `lemma:yc` (`main.tex:933-946`): `le_two_mul_log_exp_add_of_le_log`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2606_08783

open Finset

/-! ### 1. Adaptive Summation Bounds -/

/-- For a sequence `b : ℕ → ℝ` that is nonnegative everywhere and any `T : ℕ`,
`∑ t ∈ Icc 1 T, b t / (1 + ∑ i ∈ Icc 1 t, b i) ≤ Real.log (1 + ∑ t ∈ Icc 1 T, b t)`. -/
theorem sum_Icc_div_one_add_le_log {b : ℕ → ℝ} (hb : ∀ t, 0 ≤ b t) (T : ℕ) :
    ∑ t ∈ Icc 1 T, b t / (1 + ∑ i ∈ Icc 1 t, b i) ≤
      Real.log (1 + ∑ t ∈ Icc 1 T, b t) := by
  let a : ℕ → ℝ := fun k ↦ b (k + 1)
  have ha : ∀ k, 0 ≤ a k := fun k ↦ hb (k + 1)
  have hconv : ∀ n : ℕ, ∑ i ∈ Icc 1 n, b i = ∑ j ∈ range n, a j := fun n ↦ by
    rw [← Finset.Ico_succ_right_eq_Icc, Finset.sum_Ico_eq_sum_range]
    simp [a, add_comm]
  have hsum : ∑ t ∈ Icc 1 T, b t / (1 + ∑ i ∈ Icc 1 t, b i) =
      ∑ k ∈ range T, a k / (1 + ∑ j ∈ range (k + 1), a j) := by
    rw [← Finset.Ico_succ_right_eq_Icc, Finset.sum_Ico_eq_sum_range]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [add_comm 1 k, hconv (k + 1)]
  rw [hsum, hconv T]
  simpa only [div_one] using Optimization.sum_range_div_add_partialSum_le_log one_pos ha T

private lemma sub_div_rpow_le_sub_rpow_div {u v q : ℝ} (hu : 0 < u) (huv : u ≤ v)
    (hq0 : 0 < q) (hq1 : q < 1) :
    (v - u) / v ^ q ≤ (v ^ (1 - q) - u ^ (1 - q)) / (1 - q) := by
  have hv : 0 < v := lt_of_lt_of_le hu huv
  have hr : 0 < 1 - q := sub_pos.mpr hq1
  have hvq : 0 < v ^ q := Real.rpow_pos_of_pos hv q
  rw [div_le_div_iff₀ hvq hr]
  have hamgm : u ^ (1 - q) * v ^ q ≤ (1 - q) * u + q * v := by
    have h := Real.geom_mean_le_arith_mean2_weighted hr.le hq0.le hu.le hv.le (by ring)
    simpa only [Real.rpow_one] using h
  have hmul : v ^ (1 - q) * v ^ q = v := by
    rw [← Real.rpow_add hv, sub_add_cancel, Real.rpow_one]
  nlinarith

/-- For a nonnegative sequence `b : ℕ → ℝ`, exponent `q ∈ (0, 1)`, and `T : ℕ`,
`∑ t ∈ Icc 1 T, b t / (1 + ∑ i ∈ Icc 1 t, b i) ^ q ≤`
`(1 - q)⁻¹ * (1 + ∑ t ∈ Icc 1 T, b t) ^ (1 - q)`. -/
theorem sum_Icc_div_one_add_rpow_le {b : ℕ → ℝ} (hb : ∀ t, 0 ≤ b t) {q : ℝ}
    (hq0 : 0 < q) (hq1 : q < 1) (T : ℕ) :
    ∑ t ∈ Icc 1 T, b t / (1 + ∑ i ∈ Icc 1 t, b i) ^ q ≤
      (1 - q)⁻¹ * (1 + ∑ t ∈ Icc 1 T, b t) ^ (1 - q) := by
  induction T with
  | zero =>
    simp only [Finset.Icc_eq_empty_of_lt (Nat.zero_lt_one), Finset.sum_empty, add_zero,
      Real.one_rpow, mul_one]
    exact inv_nonneg.mpr (sub_pos.mpr hq1).le
  | succ k ih =>
    have hIcc : Icc 1 (k + 1) = insert (k + 1) (Icc 1 k) := by
      ext x; simp only [mem_Icc, mem_insert]; omega
    have hnot : k + 1 ∉ Icc 1 k := by simp
    rw [hIcc, Finset.sum_insert hnot]
    set S : ℝ := ∑ i ∈ Icc 1 k, b i
    have hS : 0 ≤ S := Finset.sum_nonneg fun i _ ↦ hb i
    have hS_succ : ∑ i ∈ Icc 1 (k + 1), b i = b (k + 1) + S := by
      rw [hIcc, Finset.sum_insert hnot]
    have hstep :
        b (k + 1) / (1 + (b (k + 1) + S)) ^ q ≤
          ((1 + (b (k + 1) + S)) ^ (1 - q) - (1 + S) ^ (1 - q)) / (1 - q) := by
      have h := sub_div_rpow_le_sub_rpow_div (u := 1 + S) (v := 1 + (b (k + 1) + S))
        (by linarith) (by linarith [hb (k + 1)]) hq0 hq1
      have hsub : 1 + (b (k + 1) + S) - (1 + S) = b (k + 1) := by ring
      rwa [hsub] at h
    have hcomb :
        ((1 + (b (k + 1) + S)) ^ (1 - q) - (1 + S) ^ (1 - q)) / (1 - q) +
          (1 - q)⁻¹ * (1 + S) ^ (1 - q) =
          (1 - q)⁻¹ * (1 + (b (k + 1) + S)) ^ (1 - q) := by
      ring
    rw [← hIcc]
    rw [hS_succ]
    linarith

/-! ### 2. Summation-by-Parts Identities -/

/-- Discrete summation-by-parts identity for weighted square differences over `1..T`. -/
theorem sum_Icc_mul_sub_sq_eq (β m : ℕ → ℝ) (T : ℕ) :
    ∑ t ∈ Icc 1 T, β t * (m (t - 1) ^ 2 - m t ^ 2) -
        ∑ t ∈ Icc 1 T, (β (t + 1) - β t) * m t ^ 2 =
      β 1 * m 0 ^ 2 - β (T + 1) * m T ^ 2 := by
  induction T with
  | zero => simp
  | succ k ih =>
    have hIcc : Icc 1 (k + 1) = insert (k + 1) (Icc 1 k) := by
      ext x; simp only [mem_Icc, mem_insert]; omega
    have hnot : k + 1 ∉ Icc 1 k := by simp
    rw [hIcc, Finset.sum_insert hnot, Finset.sum_insert hnot]
    simp only [Nat.add_sub_cancel]
    linarith

/-- For `1 ≤ T`, sequences `A`, `B` with `0 ≤ A 1`, `A` nondecreasing on `1..T`, `0 ≤ B (T + 1)`,
and `B t ≤ M` on `1..T`, `∑ t ∈ Icc 1 T, A t * (B t - B (t + 1)) ≤ A T * M`. -/
theorem sum_Icc_mul_sub_le_mul_of_bdd {A B : ℕ → ℝ} {T : ℕ} {M : ℝ} (hT : 1 ≤ T)
    (hA1 : 0 ≤ A 1) (hA_mono : ∀ t, 1 ≤ t → t < T → A t ≤ A (t + 1))
    (hB_last : 0 ≤ B (T + 1)) (hB_le : ∀ t, 1 ≤ t → t ≤ T → B t ≤ M) :
    ∑ t ∈ Icc 1 T, A t * (B t - B (t + 1)) ≤ A T * M := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hT
  have hsum : ∑ t ∈ Icc 1 (k + 1), A t * (B t - B (t + 1)) =
      ∑ j ∈ range (k + 1), A (j + 1) * (B (j + 1) - B (j + 2)) := by
    rw [← Finset.Ico_succ_right_eq_Icc, Finset.sum_Ico_eq_sum_range]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [add_comm 1 j, add_assoc]
  rw [hsum]
  exact Optimization.sum_mul_sub_le_mul_of_bdd (A := fun j ↦ A (j + 1)) (B := fun j ↦ B (j + 1))
    (n := k) (M := M) hA1 (fun i hi ↦ hA_mono (i + 1) (by omega) (by omega))
    hB_last (fun _t ht ↦ hB_le (_t + 1) (by omega) (by omega))

/-- For `1 ≤ T`, `0 ≤ A 1`, `A` nondecreasing on `1..T`, and `0 ≤ B (T + 1)`,
`∑ t ∈ Icc 1 T, A t * (B t - B (t + 1)) ≤ A T * (Icc 1 T).sup' ... B`. -/
theorem sum_Icc_mul_sub_le_mul_sup {A B : ℕ → ℝ} {T : ℕ} (hT : 1 ≤ T)
    (hA1 : 0 ≤ A 1) (hA_mono : ∀ t, 1 ≤ t → t < T → A t ≤ A (t + 1))
    (hB_last : 0 ≤ B (T + 1)) :
    ∑ t ∈ Icc 1 T, A t * (B t - B (t + 1)) ≤
      A T * (Icc 1 T).sup' ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hT⟩⟩ B :=
  sum_Icc_mul_sub_le_mul_of_bdd hT hA1 hA_mono hB_last fun _t ht1 htT ↦
    Finset.le_sup' B (Finset.mem_Icc.mpr ⟨ht1, htT⟩)

/-! ### 3. Self-Referential and Logarithmic Bounds -/

/-- If `0 ≤ a`, `0 ≤ y`, and `y ≤ Real.log (1 + a * y)`, then
`y ≤ 2 * Real.log (Real.exp 1 + a)`. -/
theorem le_two_mul_log_exp_add_of_le_log {a y : ℝ} (ha : 0 ≤ a) (hy : 0 ≤ y)
    (h : y ≤ Real.log (1 + a * y)) : y ≤ 2 * Real.log (Real.exp 1 + a) := by
  by_cases ha0 : a = 0
  · subst ha0
    have hy0 : y ≤ 0 := by simpa using h
    have he1 : 0 ≤ Real.log (Real.exp 1 + 0) :=
      Real.log_nonneg (by linarith [Real.exp_one_gt_d9])
    linarith
  have ha_pos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
  set e := Real.exp 1
  set C := 2 * Real.log (e + a)
  have he_gt : (271 / 100 : ℝ) < e := by linarith [Real.exp_one_gt_d9]
  have he_pos : 0 < e := Real.exp_pos 1
  have hlog_ub : Real.log (e + a) ≤ 1 + a / e := by
    have h1 : Real.log ((e + a) / e) ≤ (e + a) / e - 1 :=
      Real.log_le_sub_one_of_pos (div_pos (by linarith) he_pos)
    rw [Real.log_div (by linarith) he_pos.ne', Real.log_exp] at h1
    have h2 : (e + a) / e - 1 = a / e := by field_simp [he_pos.ne']; ring
    linarith
  have hpoly : 1 + a * C ≤ (e + a) ^ 2 := by
    have hmul : 2 * a * Real.log (e + a) ≤ 2 * a * (1 + a / e) :=
      mul_le_mul_of_nonneg_left hlog_ub (by linarith)
    have hC_eq : a * C = 2 * a * Real.log (e + a) := by simp only [C]; ring
    have h1 : 1 + 2 * a * (1 + a / e) = 1 + 2 * a + 2 / e * a ^ 2 := by ring
    have h2 : (2 / e) * a ^ 2 ≤ a ^ 2 := by
      refine mul_le_of_le_one_left (sq_nonneg a) ?_
      rw [div_le_one he_pos]
      linarith
    nlinarith
  have hC_ge : 2 ≤ C := by
    have hle : 1 ≤ Real.log (e + a) := by
      rw [← Real.log_exp 1]
      exact Real.log_le_log he_pos (by linarith)
    linarith
  have hlogC : Real.log (1 + a * C) ≤ C := by
    have hpos1 : 0 < 1 + a * C := by positivity
    have hle := Real.log_le_log hpos1 hpoly
    rwa [Real.log_pow, Nat.cast_ofNat] at hle
  by_contra hlt
  push Not at hlt
  have hyC : 0 < y - C := sub_pos.mpr hlt
  have hdiff : Real.log (1 + a * y) - Real.log (1 + a * C) < y - C := by
    have hposC : 0 < 1 + a * C := by positivity
    have hposY : 0 < 1 + a * y := by positivity
    have hdiv := Real.log_le_sub_one_of_pos (div_pos hposY hposC)
    rw [Real.log_div hposY.ne' hposC.ne'] at hdiv
    have hsub : (1 + a * y) / (1 + a * C) - 1 = a * (y - C) / (1 + a * C) := by
      field_simp [hposC.ne']
      ring
    have hle_half : a * (y - C) / (1 + a * C) ≤ (y - C) / C := by
      rw [div_le_div_iff₀ hposC (by linarith)]
      nlinarith
    have hlt_half : (y - C) / C < y - C := by
      rw [div_lt_iff₀ (by linarith)]
      nlinarith
    linarith
  linarith

private lemma exp_sub_one_mul_le_exp {t : ℝ} (ht : 0 ≤ t) :
    (Real.exp 1 - 1 - t) * Real.exp t ≤ Real.exp 1 := by
  set e := Real.exp 1
  have he_gt : (2718 / 1000 : ℝ) < e := by linarith [Real.exp_one_gt_d9]
  have he_lt : e < (2719 / 1000 : ℝ) := by linarith [Real.exp_one_lt_d9]
  have hexp_unit : ∀ s : ℝ, 0 ≤ s → s ≤ 1 → Real.exp s ≤ 1 + (e - 1) * s := fun s hs0 hs1 ↦ by
    have hconv := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (1 : ℝ))
      (show (0 : ℝ) ≤ 1 - s by linarith) hs0 (by ring)
    simp only [smul_eq_mul, mul_zero, mul_one, Real.exp_zero, zero_add] at hconv
    linarith
  by_cases ht1 : t ≤ 1
  · have hexp := hexp_unit t ht ht1
    have h2 : Real.exp t ≤ 1 + 2 * t := by nlinarith
    by_cases hneg : Real.exp 1 - 1 - t ≤ 0
    · exact (mul_nonpos_of_nonpos_of_nonneg hneg (Real.exp_pos t).le).trans (Real.exp_pos 1).le
    · push Not at hneg
      have hmul : (e - 1 - t) * Real.exp t ≤ (e - 1 - t) * (1 + 2 * t) :=
        mul_le_mul_of_nonneg_left h2 hneg.le
      have hquad : (e - 1 - t) * (1 + 2 * t) ≤ e := by
        nlinarith [sq_nonneg (t - 61 / 100)]
      exact hmul.trans hquad
  · push Not at ht1
    by_cases hte : t ≤ e - 1
    · set s := t - 1
      have hs0 : 0 ≤ s := by linarith
      have hs1 : s ≤ 1 := by linarith
      have hexps : Real.exp s ≤ 1 + (e - 1) * s := hexp_unit s hs0 hs1
      have hexpt : Real.exp t = e * Real.exp s := by
        rw [show t = 1 + s by ring, Real.exp_add]
      rw [hexpt]
      have hnonneg : 0 ≤ e - 1 - t := by linarith
      have hmul : (e - 1 - t) * (e * Real.exp s) ≤ (e - 1 - t) * (e * (1 + 2 * s)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by nlinarith) (by linarith)) hnonneg
      have hquad : (e - 2 - s) * (1 + 2 * s) ≤ 1 := by
        nlinarith [sq_nonneg (s - 11 / 100)]
      have hrewrite : (e - 1 - t) * (e * (1 + 2 * s)) = e * ((e - 2 - s) * (1 + 2 * s)) := by
        simp only [s]; ring
      rw [hrewrite] at hmul
      exact hmul.trans (by nlinarith)
    · push Not at hte
      have hnonpos : e - 1 - t ≤ 0 := by linarith
      exact (mul_nonpos_of_nonpos_of_nonneg hnonpos (Real.exp_pos t).le).trans (Real.exp_pos 1).le

/-- Elementary logarithmic product bound: for all `a ≥ 0` and `b ≥ 0`,
`Real.log (1 + a * b) ≤ Real.log (Real.exp 1 + a) * Real.log (Real.exp 1 + b)`. -/
theorem log_one_add_mul_le_log_mul_log {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Real.log (1 + a * b) ≤ Real.log (Real.exp 1 + a) * Real.log (Real.exp 1 + b) := by
  set e := Real.exp 1
  set u := Real.log (e + a)
  have he_pos : 0 < e := Real.exp_pos 1
  have hea_pos : 0 < e + a := by linarith
  have heb_pos : 0 < e + b := by linarith
  have hu_ge : 1 ≤ u := by
    rw [show (1 : ℝ) = Real.log e by rw [Real.log_exp]]
    exact Real.log_le_log he_pos (by linarith)
  have heu : Real.exp u = e + a := Real.exp_log hea_pos
  have hbern : 1 + u * (b / e) ≤ (1 + b / e) ^ u := by
    have hs : (-1 : ℝ) ≤ b / e := by
      have : (0 : ℝ) ≤ b / e := div_nonneg hb he_pos.le
      linarith
    have h := one_add_mul_self_le_rpow_one_add hs hu_ge
    simpa only [mul_comm u (b / e)] using h
  have hrpow : (e + b) ^ u = e ^ u * (1 + b / e) ^ u := by
    rw [← Real.mul_rpow he_pos.le (by positivity)]
    congr 1
    field_simp [he_pos.ne']
  have he_rpow : e ^ u = Real.exp u := by
    rw [Real.rpow_def_of_pos he_pos, Real.log_exp, one_mul]
  have hmul_b : e ^ u * (1 + u * (b / e)) = e + a + u * Real.exp (u - 1) * b := by
    rw [he_rpow, heu]
    have hexp1 : Real.exp (u - 1) = (e + a) / e := by
      rw [Real.exp_sub, Real.exp_log hea_pos]
    rw [hexp1]
    field_simp [he_pos.ne']
  have hslope : a ≤ u * Real.exp (u - 1) := by
    have hdiff := exp_sub_one_mul_le_exp (show 0 ≤ u - 1 by linarith)
    have h1 : Real.exp (u - 1) = (e + a) / e := by
      rw [Real.exp_sub, heu]
    have ha_eq : a = e * Real.exp (u - 1) - e := by rw [h1]; field_simp [he_pos.ne']; ring
    rw [ha_eq]
    have he_eq : e = Real.exp 1 := rfl
    rw [← he_eq] at hdiff
    nlinarith
  have hineq : 1 + a * b ≤ (e + b) ^ u := by
    have h1 : e ^ u * (1 + u * (b / e)) ≤ (e + b) ^ u := by
      rw [hrpow]
      exact mul_le_mul_of_nonneg_left hbern (Real.rpow_nonneg he_pos.le u)
    have he_ge1 : 1 ≤ e + a := by linarith [Real.exp_one_gt_d9]
    nlinarith [mul_le_mul_of_nonneg_right hslope hb]
  have hlog := Real.log_le_log (by positivity) hineq
  rw [Real.log_rpow heb_pos] at hlog
  nlinarith [hlog]

/-- For `1 ≤ a` and `0 ≤ b`,
`Real.log (a + b ^ (4 / 3 : ℝ)) ≤ (4 / 3 : ℝ) * Real.log (a + b)`. -/
theorem log_add_rpow_four_thirds_le {a b : ℝ} (ha : 1 ≤ a) (hb : 0 ≤ b) :
    Real.log (a + b ^ (4 / 3 : ℝ)) ≤ (4 / 3 : ℝ) * Real.log (a + b) := by
  have hab_pos : 0 < a + b := by linarith
  have ha_le : a ≤ a ^ (4 / 3 : ℝ) := by
    calc a = a ^ (1 : ℝ) := (Real.rpow_one a).symm
      _ ≤ a ^ (4 / 3 : ℝ) := Real.rpow_le_rpow_of_exponent_le ha (by norm_num)
  have hsum : a ^ (4 / 3 : ℝ) + b ^ (4 / 3 : ℝ) ≤ (a + b) ^ (4 / 3 : ℝ) := by
    have h1 : (a / (a + b)) ^ (4 / 3 : ℝ) ≤ a / (a + b) :=
      Real.rpow_le_self_of_le_one (by positivity)
        ((div_le_one hab_pos).mpr (by linarith)) (by norm_num)
    have h2 : (b / (a + b)) ^ (4 / 3 : ℝ) ≤ b / (a + b) :=
      Real.rpow_le_self_of_le_one (by positivity)
        ((div_le_one hab_pos).mpr (by linarith)) (by norm_num)
    rw [Real.div_rpow (by linarith) hab_pos.le] at h1
    rw [Real.div_rpow hb hab_pos.le] at h2
    have h3 : (a ^ (4 / 3 : ℝ) + b ^ (4 / 3 : ℝ)) / (a + b) ^ (4 / 3 : ℝ) ≤ 1 := by
      rw [add_div]
      calc a ^ (4 / 3 : ℝ) / (a + b) ^ (4 / 3 : ℝ) + b ^ (4 / 3 : ℝ) / (a + b) ^ (4 / 3 : ℝ)
          ≤ a / (a + b) + b / (a + b) := add_le_add h1 h2
        _ = 1 := by field_simp [hab_pos.ne']
    exact (div_le_one (Real.rpow_pos_of_pos hab_pos _)).mp h3
  have hineq : a + b ^ (4 / 3 : ℝ) ≤ (a + b) ^ (4 / 3 : ℝ) := by
    linarith
  have hlog := Real.log_le_log (by positivity) hineq
  rwa [Real.log_rpow hab_pos] at hlog

/-- For `0 ≤ T`,
`Real.log (Real.exp 1 + Real.log (Real.exp 1 + T) * T) ≤ 2 * Real.log (Real.exp 1 + T)`. -/
theorem log_exp_add_log_mul_le {T : ℝ} (hT : 0 ≤ T) :
    Real.log (Real.exp 1 + Real.log (Real.exp 1 + T) * T) ≤ 2 * Real.log (Real.exp 1 + T) := by
  set e := Real.exp 1
  have he_gt1 : 1 ≤ e := le_of_lt (by linarith [Real.exp_one_gt_d9])
  have heT_pos : 0 < e + T := by linarith
  have hlog_le : Real.log (e + T) ≤ e + T :=
    (Real.log_le_sub_one_of_pos heT_pos).trans (by linarith)
  have hineq : e + Real.log (e + T) * T ≤ (e + T) ^ 2 := by
    have hmul : Real.log (e + T) * T ≤ (e + T) * T := mul_le_mul_of_nonneg_right hlog_le hT
    nlinarith
  have hlog := Real.log_le_log (by
    have : 0 ≤ Real.log (e + T) := Real.log_nonneg (by linarith)
    positivity) hineq
  rwa [Real.log_pow, Nat.cast_ofNat] at hlog

/-- For `0 ≤ x` and `k : ℕ`,
`Real.log (1 + 2 * (1 + x) * x ^ 2 * (k : ℝ) ^ (3 / 2 : ℝ)) ≤`
`2 * Real.log (Real.exp 1 + x ^ 2) * Real.log (Real.exp 1 + (k + 1 : ℕ))`. -/
theorem log_one_add_two_mul_one_add_mul_sq_mul_rpow_le {x : ℝ} (hx : 0 ≤ x) (k : ℕ) :
    Real.log (1 + 2 * (1 + x) * x ^ 2 * (k : ℝ) ^ (3 / 2 : ℝ)) ≤
      2 * Real.log (Real.exp 1 + x ^ 2) * Real.log (Real.exp 1 + (k + 1 : ℕ)) := by
  set e := Real.exp 1
  have he_gt : (2718 / 1000 : ℝ) < e := by linarith [Real.exp_one_gt_d9]
  have he_pos : 0 < e := Real.exp_pos 1
  have hu_ge1 : 1 ≤ Real.log (e + x ^ 2) := by
    rw [← Real.log_exp 1]
    exact Real.log_le_log he_pos (by nlinarith [sq_nonneg x])
  have hv_ge1 : 1 ≤ Real.log (e + (k + 1 : ℕ)) := by
    rw [← Real.log_exp 1]
    exact Real.log_le_log he_pos (by linarith [Nat.cast_nonneg (α := ℝ) (k + 1)])
  by_cases hk0 : k = 0
  · subst hk0
    rw [Nat.cast_zero, Real.zero_rpow (by norm_num), mul_zero, add_zero, Real.log_one]
    positivity
  have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk0
  have hk_real : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
  by_cases hx1 : x ≤ 1
  · have ha : 2 * (1 + x) * x ^ 2 ≤ 4 * x ^ 2 := by nlinarith [sq_nonneg x]
    have hstep1 : 1 + 2 * (1 + x) * x ^ 2 * (k : ℝ) ^ (3 / 2 : ℝ) ≤
        1 + x ^ 2 * (4 * (k : ℝ) ^ (3 / 2 : ℝ)) := by
      have hk_nn : 0 ≤ (k : ℝ) ^ (3 / 2 : ℝ) := by positivity
      nlinarith [mul_le_mul_of_nonneg_right ha hk_nn]
    have hlog1 := (Real.log_le_log (by positivity) hstep1).trans
      (log_one_add_mul_le_log_mul_log (sq_nonneg x) (by positivity))
    have hsq_s : e + 4 * (k : ℝ) ^ (3 / 2 : ℝ) ≤ (e + (k + 1 : ℕ)) ^ 2 := by
      have hs_pow : (k : ℝ) ^ (3 / 2 : ℝ) = (k : ℝ) * Real.sqrt (k : ℝ) := by
        rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add (by positivity),
          Real.rpow_one, Real.sqrt_eq_rpow]
      rw [hs_pow]
      push_cast
      have hsq_lhs : (4 * ((k : ℝ) * Real.sqrt (k : ℝ))) ^ 2 = 16 * (k : ℝ) ^ 3 := by
        calc (4 * ((k : ℝ) * Real.sqrt (k : ℝ))) ^ 2
            = 16 * (k : ℝ) ^ 2 * (Real.sqrt (k : ℝ)) ^ 2 := by ring
          _ = 16 * (k : ℝ) ^ 2 * (k : ℝ) := by rw [Real.sq_sqrt (Nat.cast_nonneg k)]
          _ = 16 * (k : ℝ) ^ 3 := by ring
      have hsq_rhs : 16 * (k : ℝ) ^ 3 ≤ ((k : ℝ) ^ 2 + 7 * (k : ℝ) + 11) ^ 2 := by
        have hid : ((k : ℝ) ^ 2 + 7 * (k : ℝ) + 11) ^ 2 - 16 * (k : ℝ) ^ 3 =
            (k : ℝ) ^ 2 * ((k : ℝ) - 1) ^ 2 + 70 * (k : ℝ) ^ 2 + 154 * (k : ℝ) + 121 := by ring
        nlinarith [sq_nonneg ((k : ℝ) * ((k : ℝ) - 1)), sq_nonneg (k : ℝ),
          Nat.cast_nonneg (α := ℝ) k]
      have hlin_k : 4 * ((k : ℝ) * Real.sqrt (k : ℝ)) ≤ (k : ℝ) ^ 2 + 7 * (k : ℝ) + 11 := by
        refine le_of_pow_le_pow_left₀ (by norm_num : 2 ≠ 0) ?_ (hsq_lhs ▸ hsq_rhs)
        positivity
      nlinarith [Nat.cast_nonneg (α := ℝ) k]
    have hlog2 : Real.log (e + 4 * (k : ℝ) ^ (3 / 2 : ℝ)) ≤
        2 * Real.log (e + (k + 1 : ℕ)) := by
      have h := Real.log_le_log (by positivity) hsq_s
      rwa [Real.log_pow, Nat.cast_ofNat] at h
    nlinarith [Real.log_nonneg (show 1 ≤ e + x ^ 2 by linarith [sq_nonneg x])]
  · push Not at hx1
    by_cases hk16 : 16 ≤ k
    · have ha : 2 * (1 + x) * x ^ 2 ≤ 4 * x ^ 4 := by nlinarith [sq_nonneg x, sq_nonneg (x - 1)]
      have hsq : 1 + 2 * (1 + x) * x ^ 2 * (k : ℝ) ^ (3 / 2 : ℝ) ≤
          (1 + x ^ 2 * (2 * (k : ℝ) ^ (3 / 4 : ℝ))) ^ 2 := by
        have hk_rpow : ((k : ℝ) ^ (3 / 4 : ℝ)) ^ 2 = (k : ℝ) ^ (3 / 2 : ℝ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg k)]
          norm_num
        have hk_nn : 0 ≤ (k : ℝ) ^ (3 / 2 : ℝ) := by positivity
        have h1 : 2 * (1 + x) * x ^ 2 * (k : ℝ) ^ (3 / 2 : ℝ) ≤
            4 * x ^ 4 * (k : ℝ) ^ (3 / 2 : ℝ) := mul_le_mul_of_nonneg_right ha hk_nn
        have h2 : (1 + x ^ 2 * (2 * (k : ℝ) ^ (3 / 4 : ℝ))) ^ 2 =
            1 + 4 * x ^ 2 * (k : ℝ) ^ (3 / 4 : ℝ) +
              4 * x ^ 4 * ((k : ℝ) ^ (3 / 4 : ℝ)) ^ 2 := by ring
        rw [h2, hk_rpow]
        have : 0 ≤ 4 * x ^ 2 * (k : ℝ) ^ (3 / 4 : ℝ) := by positivity
        linarith
      have hlog1 : Real.log (1 + 2 * (1 + x) * x ^ 2 * (k : ℝ) ^ (3 / 2 : ℝ)) ≤
          2 * Real.log (1 + x ^ 2 * (2 * (k : ℝ) ^ (3 / 4 : ℝ))) := by
        have h := Real.log_le_log (by positivity) hsq
        rwa [Real.log_pow, Nat.cast_ofNat] at h
      have hlog2 := log_one_add_mul_le_log_mul_log (sq_nonneg x)
        (show 0 ≤ 2 * (k : ℝ) ^ (3 / 4 : ℝ) by positivity)
      have hk_quarter : 2 * (k : ℝ) ^ (3 / 4 : ℝ) ≤ (k + 1 : ℕ) := by
        have hk16r : (16 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk16
        have hp4 : (2 * (k : ℝ) ^ (3 / 4 : ℝ)) ^ 4 ≤ ((k : ℝ)) ^ 4 := by
          have hpow : ((k : ℝ) ^ (3 / 4 : ℝ)) ^ 4 = (k : ℝ) ^ 3 := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg k)]
            norm_num
          have hk3_nn : (0 : ℝ) ≤ (k : ℝ) ^ 3 := pow_nonneg (Nat.cast_nonneg k) 3
          calc (2 * (k : ℝ) ^ (3 / 4 : ℝ)) ^ 4
              = 16 * ((k : ℝ) ^ (3 / 4 : ℝ)) ^ 4 := by ring
            _ = 16 * (k : ℝ) ^ 3 := by rw [hpow]
            _ ≤ (k : ℝ) * (k : ℝ) ^ 3 := by nlinarith
            _ = (k : ℝ) ^ 4 := by ring
        have hle_k : 2 * (k : ℝ) ^ (3 / 4 : ℝ) ≤ (k : ℝ) :=
          le_of_pow_le_pow_left₀ (by norm_num) (Nat.cast_nonneg k) hp4
        push_cast
        linarith
      have hlog3 : Real.log (e + 2 * (k : ℝ) ^ (3 / 4 : ℝ)) ≤
          Real.log (e + (k + 1 : ℕ)) :=
        Real.log_le_log (by positivity) (by linarith)
      nlinarith
    · push Not at hk16
      by_cases hk4 : k ≤ 4
      · have hk_ub : (k : ℝ) ^ (3 / 2 : ℝ) ≤ 8 := by
          calc (k : ℝ) ^ (3 / 2 : ℝ) ≤ (4 : ℝ) ^ (3 / 2 : ℝ) :=
                Real.rpow_le_rpow (Nat.cast_nonneg k) (by exact_mod_cast hk4) (by norm_num)
            _ = 8 := by
                rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← Real.rpow_natCast,
                  ← Real.rpow_mul zero_le_two]
                norm_num
        have hpoly : 1 + 2 * (1 + x) * x ^ 2 * (k : ℝ) ^ (3 / 2 : ℝ) ≤ (e + x ^ 2) ^ 3 := by
          have h1 : 1 + 2 * (1 + x) * x ^ 2 * (k : ℝ) ^ (3 / 2 : ℝ) ≤
              1 + 16 * (1 + x) * x ^ 2 := by
            have hm := mul_le_mul_of_nonneg_left hk_ub (show 0 ≤ 2 * (1 + x) * x ^ 2 by positivity)
            linarith
          have h2 : 1 + 16 * (1 + x) * x ^ 2 ≤ (27 / 10 + x ^ 2) ^ 3 := by
            have hsos : (27 / 10 + x ^ 2) ^ 3 - (1 + 16 * (1 + x) * x ^ 2) =
                14683 / 1000 + (x ^ 3 - 2) ^ 2 +
                  (81 / 10 : ℝ) * x ^ 2 * (x - 20 / 27) ^ 2 +
                  (1283 / 900 : ℝ) * x ^ 2 := by ring
            have hnn : 0 ≤ (27 / 10 + x ^ 2) ^ 3 - (1 + 16 * (1 + x) * x ^ 2) := by
              rw [hsos]; positivity
            linarith
          have h3 : (27 / 10 + x ^ 2) ^ 3 ≤ (e + x ^ 2) ^ 3 :=
            pow_le_pow_left₀ (by positivity) (by linarith) 3
          exact h1.trans (h2.trans h3)
        have hlog1 : Real.log (1 + 2 * (1 + x) * x ^ 2 * (k : ℝ) ^ (3 / 2 : ℝ)) ≤
            3 * Real.log (e + x ^ 2) := by
          have h := Real.log_le_log (by positivity) hpoly
          rwa [Real.log_pow, Nat.cast_ofNat] at h
        have hv_ge : (3 / 2 : ℝ) ≤ Real.log (e + (k + 1 : ℕ)) := by
          have hexp3 : Real.exp 3 ≤ (e + 2) ^ 2 := by
            have he_lt : e < (2719 / 1000 : ℝ) := by linarith [Real.exp_one_lt_d9]
            have h3 : Real.exp 3 = e ^ 3 := by
              simpa only [Nat.cast_ofNat, mul_one] using Real.exp_nat_mul 1 3
            have ha : e ^ 3 ≤ (2719 / 1000 : ℝ) ^ 3 := pow_le_pow_left₀ he_pos.le he_lt.le 3
            have hb : ((2719 / 1000 : ℝ) ^ 3) ≤ (4718 / 1000 : ℝ) ^ 2 := by norm_num
            have hc' : (4718 / 1000 : ℝ) ^ 2 ≤ (e + 2) ^ 2 :=
              pow_le_pow_left₀ (by norm_num) (by linarith) 2
            exact h3 ▸ ha.trans (hb.trans hc')
          have hle2 : e + 2 ≤ e + (k + 1 : ℕ) := by
            push_cast; linarith
          have hlog3 := Real.log_le_log (Real.exp_pos 3)
            (hexp3.trans (pow_le_pow_left₀ (by positivity) hle2 2))
          rw [Real.log_exp, Real.log_pow, Nat.cast_ofNat] at hlog3
          linarith
        nlinarith
      · push Not at hk4
        by_cases hk9 : k ≤ 9
        · have hk_ub : (k : ℝ) ^ (3 / 2 : ℝ) ≤ 27 := by
            calc (k : ℝ) ^ (3 / 2 : ℝ) ≤ (9 : ℝ) ^ (3 / 2 : ℝ) :=
                  Real.rpow_le_rpow (Nat.cast_nonneg k) (by exact_mod_cast hk9) (by norm_num)
              _ = 27 := by
                  rw [show (9 : ℝ) = 3 ^ 2 by norm_num, ← Real.rpow_natCast,
                    ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3)]
                  norm_num
          have hpoly : 1 + 2 * (1 + x) * x ^ 2 * (k : ℝ) ^ (3 / 2 : ℝ) ≤ (e + x ^ 2) ^ 4 := by
            have h1 : 1 + 2 * (1 + x) * x ^ 2 * (k : ℝ) ^ (3 / 2 : ℝ) ≤
                1 + 54 * (1 + x) * x ^ 2 := by
              have hm := mul_le_mul_of_nonneg_left hk_ub
                (show 0 ≤ 2 * (1 + x) * x ^ 2 by positivity)
              linarith
            have h2 : 1 + 54 * (1 + x) * x ^ 2 ≤ (27 / 10 + x ^ 2) ^ 4 := by
              have hsos : (27 / 10 + x ^ 2) ^ 4 - (1 + 54 * (1 + x) * x ^ 2) =
                  521441 / 10000 + (2187 / 50 : ℝ) * x ^ 2 * (x - 50 / 81) ^ 2 +
                    (6049 / 750 : ℝ) * x ^ 2 + (54 / 5 : ℝ) * x ^ 6 + x ^ 8 := by ring
              have hnn : 0 ≤ (27 / 10 + x ^ 2) ^ 4 - (1 + 54 * (1 + x) * x ^ 2) := by
                rw [hsos]; positivity
              linarith
            have h3 : (27 / 10 + x ^ 2) ^ 4 ≤ (e + x ^ 2) ^ 4 :=
              pow_le_pow_left₀ (by positivity) (by linarith) 4
            exact h1.trans (h2.trans h3)
          have hlog1 : Real.log (1 + 2 * (1 + x) * x ^ 2 * (k : ℝ) ^ (3 / 2 : ℝ)) ≤
              4 * Real.log (e + x ^ 2) := by
            have h := Real.log_le_log (by positivity) hpoly
            rwa [Real.log_pow, Nat.cast_ofNat] at h
          have hv_ge : 2 ≤ Real.log (e + (k + 1 : ℕ)) := by
            have he2 : Real.exp 2 ≤ e + (k + 1 : ℕ) := by
              have he_lt : e < (2719 / 1000 : ℝ) := by linarith [Real.exp_one_lt_d9]
              have h2 : Real.exp 2 = e ^ 2 := by
                simpa only [Nat.cast_ofNat, mul_one] using Real.exp_nat_mul 1 2
              have hk6 : (6 : ℝ) ≤ (k + 1 : ℕ) := by exact_mod_cast (show 6 ≤ k + 1 by omega)
              have ha : e ^ 2 ≤ (2719 / 1000 : ℝ) ^ 2 := pow_le_pow_left₀ he_pos.le he_lt.le 2
              have hb : ((2719 / 1000 : ℝ) ^ 2) ≤ 2718 / 1000 + 6 := by norm_num
              exact h2 ▸ ha.trans (hb.trans (by linarith))
            have hlog2 := Real.log_le_log (Real.exp_pos 2) he2
            rwa [Real.log_exp] at hlog2
          nlinarith
        · push Not at hk9
          have hk_ub : (k : ℝ) ^ (3 / 2 : ℝ) ≤ 64 := by
            calc (k : ℝ) ^ (3 / 2 : ℝ) ≤ (16 : ℝ) ^ (3 / 2 : ℝ) :=
                  Real.rpow_le_rpow (Nat.cast_nonneg k)
                    (by exact_mod_cast (show k ≤ 16 by omega)) (by norm_num)
              _ = 64 := by
                  rw [show (16 : ℝ) = 4 ^ 2 by norm_num, ← Real.rpow_natCast,
                    ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 4)]
                  norm_num
          have hpoly : 1 + 2 * (1 + x) * x ^ 2 * (k : ℝ) ^ (3 / 2 : ℝ) ≤ (e + x ^ 2) ^ 5 := by
            have h1 : 1 + 2 * (1 + x) * x ^ 2 * (k : ℝ) ^ (3 / 2 : ℝ) ≤
                1 + 128 * (1 + x) * x ^ 2 := by
              have hm := mul_le_mul_of_nonneg_left hk_ub
                (show 0 ≤ 2 * (1 + x) * x ^ 2 by positivity)
              linarith
            have h2 : 1 + 128 * (1 + x) * x ^ 2 ≤ (27 / 10 + x ^ 2) ^ 5 := by
              have hsos : (27 / 10 + x ^ 2) ^ 5 - (1 + 128 * (1 + x) * x ^ 2) =
                  14248907 / 100000 + (19683 / 100 : ℝ) * x ^ 2 * (x - 6400 / 19683) ^ 2 +
                    (4602305203 / 39366000 : ℝ) * x ^ 2 + (729 / 10 : ℝ) * x ^ 6 +
                    (27 / 2 : ℝ) * x ^ 8 + x ^ 10 := by ring
              have hnn : 0 ≤ (27 / 10 + x ^ 2) ^ 5 - (1 + 128 * (1 + x) * x ^ 2) := by
                rw [hsos]; positivity
              linarith
            have h3 : (27 / 10 + x ^ 2) ^ 5 ≤ (e + x ^ 2) ^ 5 :=
              pow_le_pow_left₀ (by positivity) (by linarith) 5
            exact h1.trans (h2.trans h3)
          have hlog1 : Real.log (1 + 2 * (1 + x) * x ^ 2 * (k : ℝ) ^ (3 / 2 : ℝ)) ≤
              5 * Real.log (e + x ^ 2) := by
            have h := Real.log_le_log (by positivity) hpoly
            rwa [Real.log_pow, Nat.cast_ofNat] at h
          have hv_ge : (5 / 2 : ℝ) ≤ Real.log (e + (k + 1 : ℕ)) := by
            have he5 : Real.exp 5 ≤ (e + (k + 1 : ℕ)) ^ 2 := by
              have he_lt : e < (2719 / 1000 : ℝ) := by linarith [Real.exp_one_lt_d9]
              have h5 : Real.exp 5 = e ^ 5 := by
                simpa only [Nat.cast_ofNat, mul_one] using Real.exp_nat_mul 1 5
              have hk11 : (11 : ℝ) ≤ (k + 1 : ℕ) := by exact_mod_cast (show 11 ≤ k + 1 by omega)
              have ha : e ^ 5 ≤ (2719 / 1000 : ℝ) ^ 5 := pow_le_pow_left₀ he_pos.le he_lt.le 5
              have hb : ((2719 / 1000 : ℝ) ^ 5) ≤ (2718 / 1000 + 11 : ℝ) ^ 2 := by norm_num
              have hc' : (2718 / 1000 + 11 : ℝ) ^ 2 ≤ (e + (k + 1 : ℕ)) ^ 2 :=
                pow_le_pow_left₀ (by norm_num) (by linarith) 2
              exact h5 ▸ ha.trans (hb.trans hc')
            have hlog5 := Real.log_le_log (Real.exp_pos 5) he5
            rw [Real.log_exp, Real.log_pow, Nat.cast_ofNat] at hlog5
            linarith
          nlinarith

/-- For `0 ≤ d`, `1 ≤ lam`, and `1 ≤ T`,
`72 * d * Real.log (Real.exp 1 + 36 * d * (lam * T) ^ (4 / 3 : ℝ)) ≤`
`2 * max 12 (96 * d * Real.log (Real.exp 1 + 36 * d * lam)) * Real.log (Real.exp 1 + T)`. -/
theorem mul_log_exp_add_rpow_four_thirds_le {d lam : ℝ} {T : ℕ} (hd : 0 ≤ d) (hlam : 1 ≤ lam)
    (hT : 1 ≤ T) :
    72 * d * Real.log (Real.exp 1 + 36 * d * (lam * (T : ℝ)) ^ (4 / 3 : ℝ)) ≤
      2 * max 12 (96 * d * Real.log (Real.exp 1 + 36 * d * lam)) *
        Real.log (Real.exp 1 + T) := by
  set e := Real.exp 1
  set c := 36 * d
  set U := Real.log (e + c * lam)
  set V := Real.log (e + (T : ℝ))
  have he_gt : (2718 / 1000 : ℝ) < e := by linarith [Real.exp_one_gt_d9]
  have he_pos : 0 < e := Real.exp_pos 1
  have hc : 0 ≤ c := by positivity
  have hT_real : (1 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT
  have hU_ge1 : 1 ≤ U := by
    rw [← Real.log_exp 1]
    exact Real.log_le_log he_pos (by nlinarith)
  have hV_ge1 : 1 ≤ V := by
    rw [← Real.log_exp 1]
    exact Real.log_le_log he_pos (by linarith)
  by_cases hc0 : c = 0
  · have hd0 : d = 0 := by linarith
    subst hd0; simp only [zero_mul, mul_zero]; positivity
  have hc_pos : 0 < c := lt_of_le_of_ne hc (Ne.symm hc0)
  have hUV_bound : Real.log (1 + (c * lam * (T : ℝ)) ^ (4 / 3 : ℝ)) ≤ (4 / 3 : ℝ) * (U * V) := by
    have h1 := log_add_rpow_four_thirds_le (a := 1) (b := c * lam * (T : ℝ)) le_rfl (by positivity)
    have h2 : Real.log (1 + (c * lam) * (T : ℝ)) ≤ U * V :=
      log_one_add_mul_le_log_mul_log (by positivity) (Nat.cast_nonneg T)
    nlinarith
  have hd_eq : 72 * d = 2 * c := by simp only [c]; ring
  have hrhs_eq : 2 * max 12 (96 * d * U) = max 24 ((16 / 3 : ℝ) * c * U) := by
    rw [mul_max_of_nonneg _ _ zero_le_two]
    congr 1
    · norm_num
    · simp only [c]; ring
  rw [hd_eq, hrhs_eq]
  by_cases hc1 : 1 ≤ c
  · have hc_pow : c ≤ c ^ (4 / 3 : ℝ) := by
      calc c = c ^ (1 : ℝ) := (Real.rpow_one c).symm
        _ ≤ c ^ (4 / 3 : ℝ) := Real.rpow_le_rpow_of_exponent_le hc1 (by norm_num)
    have hprod : e + c * (lam * (T : ℝ)) ^ (4 / 3 : ℝ) ≤
        e * (1 + (c * lam * (T : ℝ)) ^ (4 / 3 : ℝ)) := by
      have hr : c ^ (4 / 3 : ℝ) * (lam * (T : ℝ)) ^ (4 / 3 : ℝ) =
          (c * lam * (T : ℝ)) ^ (4 / 3 : ℝ) := by
        rw [← Real.mul_rpow hc (by positivity)]
        congr 1; simp only [c]; ring
      have hmul := mul_le_mul_of_nonneg_right hc_pow
        (show 0 ≤ (lam * (T : ℝ)) ^ (4 / 3 : ℝ) by positivity)
      rw [hr] at hmul
      nlinarith [Real.rpow_nonneg (show 0 ≤ c * lam * (T : ℝ) by positivity) (4 / 3 : ℝ)]
    have hlog_step : Real.log (e + c * (lam * (T : ℝ)) ^ (4 / 3 : ℝ)) ≤
        1 + (4 / 3 : ℝ) * (U * V) := by
      have h := Real.log_le_log (by positivity) hprod
      rw [Real.log_mul he_pos.ne' (by positivity), Real.log_exp] at h
      linarith
    have h1 : 2 * c * Real.log (e + c * (lam * (T : ℝ)) ^ (4 / 3 : ℝ)) ≤
        (16 / 3 : ℝ) * c * U * V := by
      have hUV1 : 1 ≤ U * V := by nlinarith
      nlinarith
    exact h1.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by linarith))
  · push Not at hc1
    have hprod : e + c * (lam * (T : ℝ)) ^ (4 / 3 : ℝ) ≤
        (e + c ^ (-(1 / 3 : ℝ))) * (1 + (c * lam * (T : ℝ)) ^ (4 / 3 : ℝ)) := by
      have hc_eq : c * (lam * (T : ℝ)) ^ (4 / 3 : ℝ) =
          c ^ (-(1 / 3 : ℝ)) * (c * lam * (T : ℝ)) ^ (4 / 3 : ℝ) := by
        rw [show c * lam * (T : ℝ) = c * (lam * (T : ℝ)) by ring,
          Real.mul_rpow hc (by positivity), ← mul_assoc, ← Real.rpow_add hc_pos]
        norm_num
      rw [hc_eq]
      nlinarith [Real.rpow_nonneg hc (-(1 / 3 : ℝ)),
        Real.rpow_nonneg (show 0 ≤ c * lam * (T : ℝ) by positivity) (4 / 3 : ℝ)]
    have hlog_step : Real.log (e + c * (lam * (T : ℝ)) ^ (4 / 3 : ℝ)) ≤
        Real.log (e + c ^ (-(1 / 3 : ℝ))) + (4 / 3 : ℝ) * (U * V) := by
      have h := Real.log_le_log (by positivity) hprod
      rw [Real.log_mul (by positivity) (by positivity)] at h
      linarith
    have hterm1 : 2 * c * Real.log (e + c ^ (-(1 / 3 : ℝ))) ≤ 4 * V := by
      have hlog_ub : Real.log (e + c ^ (-(1 / 3 : ℝ))) ≤ 1 + c ^ (-(1 / 3 : ℝ)) / e := by
        have h1 := Real.log_le_sub_one_of_pos
          (div_pos (show 0 < e + c ^ (-(1 / 3 : ℝ)) by positivity) he_pos)
        rw [Real.log_div (by positivity) he_pos.ne', Real.log_exp] at h1
        have h2 : (e + c ^ (-(1 / 3 : ℝ))) / e - 1 = c ^ (-(1 / 3 : ℝ)) / e := by
          field_simp [he_pos.ne']; ring
        linarith
      have hmul_c : c * c ^ (-(1 / 3 : ℝ)) = c ^ (2 / 3 : ℝ) := by
        have h1 : c ^ (1 : ℝ) * c ^ (-(1 / 3 : ℝ)) = c ^ (2 / 3 : ℝ) := by
          rw [← Real.rpow_add hc_pos]; norm_num
        simpa only [Real.rpow_one] using h1
      have hc23 : c ^ (2 / 3 : ℝ) ≤ 1 := Real.rpow_le_one hc hc1.le (by norm_num)
      have hm := mul_le_mul_of_nonneg_left hlog_ub (show 0 ≤ 2 * c by positivity)
      have heq : 2 * c * (1 + c ^ (-(1 / 3 : ℝ)) / e) =
          2 * c + 2 * ((c * c ^ (-(1 / 3 : ℝ))) / e) := by ring
      rw [heq, hmul_c] at hm
      have hdiv_e : c ^ (2 / 3 : ℝ) / e ≤ 1 :=
        div_le_one_of_le₀ (hc23.trans (by linarith)) he_pos.le
      nlinarith
    have hsum : 2 * c * Real.log (e + c * (lam * (T : ℝ)) ^ (4 / 3 : ℝ)) ≤
        4 * V + (8 / 3 : ℝ) * c * U * V := by nlinarith
    by_cases hcmp : (8 / 3 : ℝ) * c * U ≤ 20
    · have h24 : 4 * V + (8 / 3 : ℝ) * c * U * V ≤ 24 * V := by nlinarith
      exact (hsum.trans h24).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith))
    · push Not at hcmp
      have h163 : 4 * V + (8 / 3 : ℝ) * c * U * V ≤ (16 / 3 : ℝ) * c * U * V := by nlinarith
      exact (hsum.trans h163).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (by linarith))

end Papers.arxiv_2606_08783
