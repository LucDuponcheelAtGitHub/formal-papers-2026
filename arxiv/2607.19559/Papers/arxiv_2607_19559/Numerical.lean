module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hassan Tavakoli, Thinh Nguyen, Bella Bose,
   "Combinatorial Capacity Bounds for the $q$-ary Deletion Channel", arXiv:2607.19559 (v2),
   https://arxiv.org/abs/2607.19559v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_19559.TighterBound

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# Numerical Verification and Benchmark Ordering (`arXiv:2607.19559v2`)

This module formalizes Section 5 (`\label{sec:numerical}`, *Numerical Verification*, Table
`tab:compare`) and the benchmark lower-bound comparisons of Hassan Tavakoli, Thinh Nguyen, and
Bella Bose, *"Combinatorial Capacity Bounds for the $q$-ary Deletion Channel"*
(`arXiv:2607.19559v2`), under standard Lean axioms on top of
`Papers.arxiv_2607_19559.TighterBound`:

1. **Constant-factor binary lower bounds and crossover threshold**: defines the Drinea–Mitzenmacher
   bound $0.1185(1 - d)$ (`drineaMitzenmacherLB`) and Rubinstein–Con bound $0.1221(1 - d)$
   (`rubinsteinConLB`) from Section 3, proves their ordering, and verifies
   the crossover of `lb1 2 d` across $d \approx 0.193258$ at $d = 0.19$ and $d = 0.20$.
2. **Kanoria–Montanari small-deletion expansion and general lower-bound ordering**: defines the
   binary asymptotic curve $\mathrm{KM}(d) = 1 + d\log_2 d - 1.15416\, d + 1.67815\, d^2$
   (`kanoriaMontanariKM`) and proves that `lb1 q d ≤ lbPlus q n d` for all $q, n \ge 1$ and
   $d \in [0, 1]$ (`lb1_le_lbPlus`), with strict inequality `lb1 q d < lbPlus q n d` for
   $q, n \ge 2$ and $d \in (0, 1)$ (`lb1_lt_lbPlus`).
3. **Table `tab:compare` capacity sandwich ordering**: proves the analytical ordering
   $\mathrm{LB}_1 \le \mathrm{LB}_2 \le \mathrm{LB}^+ \le C_{q,n} \le \mathrm{UB}$ across all
   $18$ parameter triples $(q, n, d) \in \{2, 3\} \times \{3, 5, 10\} \times \{0.05, 0.10, 0.20\}$
   (`table_compare_ordering`), as well as the binary Kanoria–Montanari ordering
   $\mathrm{LB}_1 \le \mathrm{LB}_2 \le \mathrm{KM} \le \mathrm{LB}^+$ across all $9$ binary
   parameter triples (`table_compare_km_ordering`).

## Main declarations

* `Papers.arxiv_2607_19559.drineaMitzenmacherLB`,
  `Papers.arxiv_2607_19559.drineaMitzenmacherLB_def`,
  `Papers.arxiv_2607_19559.rubinsteinConLB`,
  `Papers.arxiv_2607_19559.rubinsteinConLB_def`,
  `Papers.arxiv_2607_19559.drineaMitzenmacherLB_le_rubinsteinConLB`,
  `Papers.arxiv_2607_19559.lb1_gt_rubinsteinConLB_at_nineteen_hundredths`,
  `Papers.arxiv_2607_19559.lb1_lt_rubinsteinConLB_at_one_fifth`:
  binary constant-factor lower bounds and crossover threshold around $d \approx 0.193258$.
* `Papers.arxiv_2607_19559.kanoriaMontanariKM`,
  `Papers.arxiv_2607_19559.kanoriaMontanariKM_def`,
  `Papers.arxiv_2607_19559.lb1_le_lbPlus`,
  `Papers.arxiv_2607_19559.lb1_lt_lbPlus`:
  Kanoria–Montanari binary curve and general ordering between `lb1` and `lbPlus`.
* `Papers.arxiv_2607_19559.tableRowOrdering`,
  `Papers.arxiv_2607_19559.tableRowOrdering_iff`,
  `Papers.arxiv_2607_19559.table_compare_ordering`,
  `Papers.arxiv_2607_19559.table_compare_km_ordering`:
  Section 5 Table `tab:compare` sandwich ordering across all $18$ grid points.

## Source correspondence

Corresponds to Section 5 (`\label{sec:numerical}`, Table `tab:compare`) and Section 3 benchmark
remarks of `CameraReadyDC.tex` (`arXiv:2607.19559v2`):

* Section 3 Remark (`0.1185(1-d)`, `0.1221(1-d)`, `d ≈ 0.193258`): `drineaMitzenmacherLB`,
  `rubinsteinConLB`, `drineaMitzenmacherLB_le_rubinsteinConLB`,
  `lb1_gt_rubinsteinConLB_at_nineteen_hundredths`, `lb1_lt_rubinsteinConLB_at_one_fifth`.
* Section 5 (`\label{sec:numerical}`, `KM` formula and Table `tab:compare`): `kanoriaMontanariKM`,
  `lb1_le_lbPlus`, `lb1_lt_lbPlus`, `tableRowOrdering`, `table_compare_ordering`,
  `table_compare_km_ordering`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open scoped BigOperators
open InformationTheory PaperLib.InformationTheory

namespace Papers.arxiv_2607_19559

/-! ### 1. Constant-factor binary lower bounds and crossover threshold -/

section ConstantFactorBenchmarks

/-- Drinea–Mitzenmacher constant-factor binary deletion capacity lower bound
`0.1185 * (1 - d)`. -/
def drineaMitzenmacherLB (d : ℝ) : ℝ :=
  (1185 / 10000 : ℝ) * (1 - d)

/-- Definitional unfolding of `drineaMitzenmacherLB`. -/
theorem drineaMitzenmacherLB_def (d : ℝ) :
    drineaMitzenmacherLB d = (1185 / 10000 : ℝ) * (1 - d) :=
  rfl

/-- Rubinstein–Con constant-factor binary deletion capacity lower bound `0.1221 * (1 - d)`. -/
def rubinsteinConLB (d : ℝ) : ℝ :=
  (1221 / 10000 : ℝ) * (1 - d)

/-- Definitional unfolding of `rubinsteinConLB`. -/
theorem rubinsteinConLB_def (d : ℝ) :
    rubinsteinConLB d = (1221 / 10000 : ℝ) * (1 - d) :=
  rfl

/-- For `d ≤ 1`, `drineaMitzenmacherLB d ≤ rubinsteinConLB d`. -/
theorem drineaMitzenmacherLB_le_rubinsteinConLB {d : ℝ} (hd1 : d ≤ 1) :
    drineaMitzenmacherLB d ≤ rubinsteinConLB d := by
  rw [drineaMitzenmacherLB_def, rubinsteinConLB_def]
  have h1d : 0 ≤ 1 - d := sub_nonneg.mpr hd1
  linarith

private lemma mul_logb_two_le_of_shift {x : ℝ} (hx : 0 < x) (m : ℕ)
    (hr_lo : (1 / 2 : ℝ) ≤ (2 : ℝ) ^ m * x) (hr_hi : (2 : ℝ) ^ m * x ≤ 1) :
    x * Real.logb 2 x ≤
      -(x * ((m : ℝ) + (1 - (2 : ℝ) ^ m * x) / (0.6931471808 : ℝ))) := by
  set r : ℝ := (2 : ℝ) ^ m * x
  have hr_pos : 0 < r := lt_of_lt_of_le (by norm_num) hr_lo
  have hlog2_lo : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
  have hlog2_hi : Real.log 2 < (0.6931471808 : ℝ) := Real.log_two_lt_d9
  have hlog2_pos : 0 < Real.log (2 : ℝ) := by linarith
  have hx_eq : x = r / (2 : ℝ) ^ m := by
    dsimp [r]
    field_simp [(by positivity : (2 : ℝ) ^ m ≠ 0)]
  have hlog_r : Real.log r ≤ r - 1 := Real.log_le_sub_one_of_pos hr_pos
  have hneg_log_x : (m : ℝ) * Real.log 2 + (1 - r) ≤ -Real.log x := by
    rw [hx_eq, Real.log_div hr_pos.ne' (by positivity), Real.log_pow]
    linarith
  have hdiv : ((m : ℝ) * Real.log 2 + (1 - r)) / Real.log 2 ≤ -Real.logb 2 x := by
    rw [Real.logb, ← neg_div]
    exact div_le_div_of_nonneg_right hneg_log_x hlog2_pos.le
  have h1r_nn : 0 ≤ 1 - r := sub_nonneg.mpr hr_hi
  have hterm : (1 - r) / (0.6931471808 : ℝ) ≤ (1 - r) / Real.log 2 :=
    div_le_div_of_nonneg_left h1r_nn hlog2_pos hlog2_hi.le
  have hsplit : ((m : ℝ) * Real.log 2 + (1 - r)) / Real.log 2 =
      (m : ℝ) + (1 - r) / Real.log 2 := by
    rw [add_div, mul_div_cancel_right₀ _ hlog2_pos.ne']
  have hmul := mul_le_mul_of_nonneg_left (by linarith :
    (m : ℝ) + (1 - r) / (0.6931471808 : ℝ) ≤ -Real.logb 2 x) hx.le
  linarith [show x * (-Real.logb 2 x) = -(x * Real.logb 2 x) by ring]

private lemma mul_logb_two_ge_of_shift {x : ℝ} (hx : 0 < x) (m : ℕ)
    (hr_lo : (1 / 2 : ℝ) ≤ (2 : ℝ) ^ m * x) (hr_hi : (2 : ℝ) ^ m * x ≤ 1) :
    -(x * ((m : ℝ) + ((2 : ℝ) ^ m * x)⁻¹ * (1 - (2 : ℝ) ^ m * x) / (0.6931471803 : ℝ))) ≤
      x * Real.logb 2 x := by
  set r : ℝ := (2 : ℝ) ^ m * x
  have hr_pos : 0 < r := lt_of_lt_of_le (by norm_num) hr_lo
  have hlog2_lo : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
  have hlog2_pos : 0 < Real.log (2 : ℝ) := by linarith
  have hx_eq : x = r / (2 : ℝ) ^ m := by
    dsimp [r]
    field_simp [(by positivity : (2 : ℝ) ^ m ≠ 0)]
  have hlog_inv := Real.log_le_sub_one_of_pos (inv_pos.mpr hr_pos)
  rw [Real.log_inv] at hlog_inv
  have hinv_sub : r⁻¹ - 1 = r⁻¹ * (1 - r) := by
    field_simp [hr_pos.ne']
  rw [hinv_sub] at hlog_inv
  have hneg_log_x : -Real.log x ≤ (m : ℝ) * Real.log 2 + r⁻¹ * (1 - r) := by
    rw [hx_eq, Real.log_div hr_pos.ne' (by positivity), Real.log_pow]
    linarith
  have hdiv : -Real.logb 2 x ≤ ((m : ℝ) * Real.log 2 + r⁻¹ * (1 - r)) / Real.log 2 := by
    rw [Real.logb, ← neg_div]
    exact div_le_div_of_nonneg_right hneg_log_x hlog2_pos.le
  have h1r_nn : 0 ≤ r⁻¹ * (1 - r) := mul_nonneg (inv_nonneg.mpr hr_pos.le) (sub_nonneg.mpr hr_hi)
  have hterm : r⁻¹ * (1 - r) / Real.log 2 ≤ r⁻¹ * (1 - r) / (0.6931471803 : ℝ) :=
    div_le_div_of_nonneg_left h1r_nn (by norm_num) hlog2_lo.le
  have hsplit : ((m : ℝ) * Real.log 2 + r⁻¹ * (1 - r)) / Real.log 2 =
      (m : ℝ) + r⁻¹ * (1 - r) / Real.log 2 := by
    rw [add_div, mul_div_cancel_right₀ _ hlog2_pos.ne']
  have hmul := mul_le_mul_of_nonneg_left (by linarith :
    -Real.logb 2 x ≤ (m : ℝ) + r⁻¹ * (1 - r) / (0.6931471803 : ℝ)) hx.le
  linarith [show x * (-Real.logb 2 x) = -(x * Real.logb 2 x) by ring]

private lemma mul_logb_two_le_of_sq_shift {x u : ℝ} (hx : 0 < x) (hu : 0 < u) (hu1 : u ≤ 1)
    (m : ℕ) (hsq : (2 : ℝ) ^ m * x ≤ u ^ 2) :
    x * Real.logb 2 x ≤
      -(x * ((m : ℝ) + 2 * (1 - u) / (0.6931471808 : ℝ))) := by
  set r : ℝ := (2 : ℝ) ^ m * x
  have hr_pos : 0 < r := mul_pos (by positivity) hx
  have hlog2_lo : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
  have hlog2_hi : Real.log 2 < (0.6931471808 : ℝ) := Real.log_two_lt_d9
  have hlog2_pos : 0 < Real.log (2 : ℝ) := by linarith
  have hx_eq : x = r / (2 : ℝ) ^ m := by
    dsimp [r]
    field_simp [(by positivity : (2 : ℝ) ^ m ≠ 0)]
  have hlog_r : Real.log r ≤ 2 * (u - 1) := by
    have h1 : Real.log r ≤ Real.log (u ^ 2) := Real.log_le_log hr_pos hsq
    have h2 : Real.log u ≤ u - 1 := Real.log_le_sub_one_of_pos hu
    rw [Real.log_pow] at h1
    norm_num at h1
    linarith
  have hneg_log_x : (m : ℝ) * Real.log 2 + 2 * (1 - u) ≤ -Real.log x := by
    rw [hx_eq, Real.log_div hr_pos.ne' (by positivity), Real.log_pow]
    linarith
  have hdiv : ((m : ℝ) * Real.log 2 + 2 * (1 - u)) / Real.log 2 ≤ -Real.logb 2 x := by
    rw [Real.logb, ← neg_div]
    exact div_le_div_of_nonneg_right hneg_log_x hlog2_pos.le
  have h1u_nn : 0 ≤ 2 * (1 - u) := mul_nonneg (by norm_num) (sub_nonneg.mpr hu1)
  have hterm : 2 * (1 - u) / (0.6931471808 : ℝ) ≤ 2 * (1 - u) / Real.log 2 :=
    div_le_div_of_nonneg_left h1u_nn hlog2_pos hlog2_hi.le
  have hsplit : ((m : ℝ) * Real.log 2 + 2 * (1 - u)) / Real.log 2 =
      (m : ℝ) + 2 * (1 - u) / Real.log 2 := by
    rw [add_div, mul_div_cancel_right₀ _ hlog2_pos.ne']
  have hmul :
      x * ((m : ℝ) + 2 * (1 - u) / (0.6931471808 : ℝ)) ≤ x * (-Real.logb 2 x) :=
    mul_le_mul_of_nonneg_left (by linarith) hx.le
  linarith [show x * (-Real.logb 2 x) = -(x * Real.logb 2 x) by ring]

private lemma mul_logb_two_ge_of_fourth_shift {x u : ℝ} (hx : 0 < x) (hu : 0 < u) (hu1 : u ≤ 1)
    (m : ℕ) (hfourth : u ^ 4 ≤ (2 : ℝ) ^ m * x) :
    -(x * ((m : ℝ) + 4 * u⁻¹ * (1 - u) / (0.6931471803 : ℝ))) ≤
      x * Real.logb 2 x := by
  set r : ℝ := (2 : ℝ) ^ m * x
  have hr_pos : 0 < r := mul_pos (by positivity) hx
  have hlog2_lo : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
  have hlog2_pos : 0 < Real.log (2 : ℝ) := by linarith
  have hx_eq : x = r / (2 : ℝ) ^ m := by
    dsimp [r]
    field_simp [(by positivity : (2 : ℝ) ^ m ≠ 0)]
  have hlog_inv := Real.log_le_sub_one_of_pos (inv_pos.mpr hu)
  rw [Real.log_inv] at hlog_inv
  have hinv_sub : u⁻¹ - 1 = u⁻¹ * (1 - u) := by
    field_simp [hu.ne']
  rw [hinv_sub] at hlog_inv
  have hlog_r : -Real.log r ≤ 4 * u⁻¹ * (1 - u) := by
    have h1 : Real.log (u ^ 4) ≤ Real.log r := Real.log_le_log (pow_pos hu 4) hfourth
    rw [Real.log_pow] at h1
    norm_num at h1
    linarith
  have hneg_log_x : -Real.log x ≤ (m : ℝ) * Real.log 2 + 4 * u⁻¹ * (1 - u) := by
    rw [hx_eq, Real.log_div hr_pos.ne' (by positivity), Real.log_pow]
    linarith
  have hdiv : -Real.logb 2 x ≤ ((m : ℝ) * Real.log 2 + 4 * u⁻¹ * (1 - u)) / Real.log 2 := by
    rw [Real.logb, ← neg_div]
    exact div_le_div_of_nonneg_right hneg_log_x hlog2_pos.le
  have h1u_nn : 0 ≤ 4 * u⁻¹ * (1 - u) :=
    mul_nonneg (mul_nonneg (by norm_num) (inv_nonneg.mpr hu.le)) (sub_nonneg.mpr hu1)
  have hterm : 4 * u⁻¹ * (1 - u) / Real.log 2 ≤ 4 * u⁻¹ * (1 - u) / (0.6931471803 : ℝ) :=
    div_le_div_of_nonneg_left h1u_nn (by norm_num) hlog2_lo.le
  have hsplit : ((m : ℝ) * Real.log 2 + 4 * u⁻¹ * (1 - u)) / Real.log 2 =
      (m : ℝ) + 4 * u⁻¹ * (1 - u) / Real.log 2 := by
    rw [add_div, mul_div_cancel_right₀ _ hlog2_pos.ne']
  have hmul := mul_le_mul_of_nonneg_left (by linarith :
    -Real.logb 2 x ≤ (m : ℝ) + 4 * u⁻¹ * (1 - u) / (0.6931471803 : ℝ)) hx.le
  linarith [show x * (-Real.logb 2 x) = -(x * Real.logb 2 x) by ring]

/-- At `d = 0.19`, the basic uniform-input lower bound `lb1 2 (19 / 100)` still strictly exceeds
`rubinsteinConLB (19 / 100)`. -/
theorem lb1_gt_rubinsteinConLB_at_nineteen_hundredths :
    rubinsteinConLB (19 / 100) < lb1 2 (19 / 100) := by
  have h1 := mul_logb_two_ge_of_fourth_shift (x := 19 / 100) (u := 93369 / 100000)
    (by norm_num) (by norm_num) (by norm_num) 2 (by norm_num)
  have h2 := mul_logb_two_ge_of_fourth_shift (x := 81 / 100) (u := 94868 / 100000)
    (by norm_num) (by norm_num) (by norm_num) 0 (by norm_num)
  rw [lb1_def, rubinsteinConLB_def, binEntropyBase2_eq_logb]
  have hlog2 : Real.logb 2 ((2 : ℕ) : ℝ) = 1 := by simp
  rw [hlog2]
  have hrw : (1 - (19 / 100 : ℝ)) * 1 -
      (-(19 / 100 : ℝ) * Real.logb 2 (19 / 100) -
        (1 - (19 / 100 : ℝ)) * Real.logb 2 (1 - (19 / 100 : ℝ))) =
      81 / 100 + (19 / 100 : ℝ) * Real.logb 2 (19 / 100) +
        (81 / 100 : ℝ) * Real.logb 2 (81 / 100) := by norm_num; ring
  rw [hrw]
  norm_num at h1 h2 ⊢
  linarith

/-- At `d = 0.20`, `lb1 2 (1 / 5)` falls strictly below `rubinsteinConLB (1 / 5)`, confirming the
crossover threshold $d \approx 0.193258$. -/
theorem lb1_lt_rubinsteinConLB_at_one_fifth :
    lb1 2 (1 / 5) < rubinsteinConLB (1 / 5) := by
  have h1 := mul_logb_two_le_of_sq_shift (x := 1 / 5) (u := 89443 / 100000)
    (by norm_num) (by norm_num) (by norm_num) 2 (by norm_num)
  have h2 := mul_logb_two_le_of_sq_shift (x := 4 / 5) (u := 89443 / 100000)
    (by norm_num) (by norm_num) (by norm_num) 0 (by norm_num)
  rw [lb1_def, rubinsteinConLB_def, binEntropyBase2_eq_logb]
  have hlog2 : Real.logb 2 ((2 : ℕ) : ℝ) = 1 := by simp
  rw [hlog2]
  have hrw : (1 - (1 / 5 : ℝ)) * 1 -
      (-(1 / 5 : ℝ) * Real.logb 2 (1 / 5) -
        (1 - (1 / 5 : ℝ)) * Real.logb 2 (1 - (1 / 5 : ℝ))) =
      4 / 5 + (1 / 5 : ℝ) * Real.logb 2 (1 / 5) +
        (4 / 5 : ℝ) * Real.logb 2 (4 / 5) := by norm_num; ring
  rw [hrw]
  norm_num at h1 h2 ⊢
  linarith

end ConstantFactorBenchmarks

/-! ### 2. Kanoria–Montanari curve and general lower-bound ordering -/

section KanoriaMontanariAndGeneralBounds

/-- Kanoria–Montanari small-deletion asymptotic expansion for the binary deletion channel (`q = 2`):
$\mathrm{KM}(d) = 1 + d\log_2 d - 1.15416\, d + 1.67815\, d^2$. -/
def kanoriaMontanariKM (d : ℝ) : ℝ :=
  1 + d * Real.logb 2 d - (115416 / 100000 : ℝ) * d + (167815 / 100000 : ℝ) * d ^ 2

/-- Definitional unfolding of `kanoriaMontanariKM`. -/
theorem kanoriaMontanariKM_def (d : ℝ) :
    kanoriaMontanariKM d =
      1 + d * Real.logb 2 d - (115416 / 100000 : ℝ) * d + (167815 / 100000 : ℝ) * d ^ 2 :=
  rfl

/-- For every `1 ≤ n` and `0 ≤ d ≤ 1`, `lb1 q d ≤ lbPlus q n d`. -/
theorem lb1_le_lbPlus (q : ℕ) {n : ℕ} (hn : 1 ≤ n) {d : ℝ} (hd0 : 0 ≤ d) (hd1 : d ≤ 1) :
    lb1 q d ≤ lbPlus q n d := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hbin : 0 ≤ binomialEntropyBase2 n (1 - d) / (n : ℝ) :=
    div_nonneg (binomialEntropyBase2_nonneg (sub_nonneg.mpr hd1) (sub_le_self 1 hd0)) hn_pos.le
  have hdel : 0 ≤ deltaCorrection q n d / (n : ℝ) :=
    div_nonneg (deltaCorrection_nonneg q n hd0 hd1) hn_pos.le
  rw [lb1_def, lbPlus_def]
  linarith

/-- For every `2 ≤ q`, `2 ≤ n`, and `0 < d < 1`, `lb1 q d < lbPlus q n d` strictly. -/
theorem lb1_lt_lbPlus {q n : ℕ} (hq : 2 ≤ q) (hn : 2 ≤ n) {d : ℝ} (hd0 : 0 < d) (hd1 : d < 1) :
    lb1 q d < lbPlus q n d := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hbin : 0 ≤ binomialEntropyBase2 n (1 - d) / (n : ℝ) :=
    div_nonneg (binomialEntropyBase2_nonneg (sub_nonneg.mpr hd1.le) (sub_le_self 1 hd0.le))
      hn_pos.le
  have hdel_pos : 0 < deltaCorrection q n d / (n : ℝ) :=
    div_pos (deltaCorrection_cert_pos q n hq hn d hd0 hd1).2.2 hn_pos
  rw [lb1_def, lbPlus_def]
  linarith

end KanoriaMontanariAndGeneralBounds

/-! ### 3. Table `tab:compare` capacity sandwich ordering -/

section TableCompareVerification

/-- The Table `tab:compare` capacity sandwich ordering at `(q, n, d)`:
$\mathrm{LB}_1(q, d) \le \mathrm{LB}_2(q, d) \le \mathrm{LB}^+(q, n, d) \le C_{q,n}(d) \le
\mathrm{UB}(q, d)$. -/
def tableRowOrdering (q n : ℕ) (d : ℝ) (hd0 : 0 ≤ d) (hd1 : d ≤ 1) : Prop :=
  lb1 q d ≤ lb2 q d ∧
    lb2 q d ≤ lbPlus q n d ∧
    lbPlus q n d ≤ deletionPerSymbolCapacity (Fin q) n d hd0 hd1 ∧
    deletionPerSymbolCapacity (Fin q) n d hd0 hd1 ≤ ub q d

/-- Definitional characterization of `tableRowOrdering`. -/
@[simp]
theorem tableRowOrdering_iff (q n : ℕ) (d : ℝ) (hd0 : 0 ≤ d) (hd1 : d ≤ 1) :
    tableRowOrdering q n d hd0 hd1 ↔
      lb1 q d ≤ lb2 q d ∧
        lb2 q d ≤ lbPlus q n d ∧
        lbPlus q n d ≤ deletionPerSymbolCapacity (Fin q) n d hd0 hd1 ∧
        deletionPerSymbolCapacity (Fin q) n d hd0 hd1 ≤ ub q d :=
  Iff.rfl

private lemma binomialEntropyBase2_eq_neg_sum_mul_logb (n : ℕ) (d : ℝ) :
    binomialEntropyBase2 n (1 - d) =
      -∑ k ∈ Finset.range (n + 1),
        ((n.choose k : ℝ) * d ^ k * (1 - d) ^ (n - k)) *
          Real.logb 2 ((n.choose k : ℝ) * d ^ k * (1 - d) ^ (n - k)) := by
  rw [binomialEntropyBase2_one_sub, binomialEntropyBase2_def, Finset.sum_div,
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Real.negMulLog_def]
  dsimp only
  rw [Real.logb]
  ring

private lemma mul_logb_term_nonpos (n k : ℕ) {d : ℝ} (hd0 : 0 ≤ d) (hd1 : d ≤ 1) :
    ((n.choose k : ℝ) * d ^ k * (1 - d) ^ (n - k)) *
      Real.logb 2 ((n.choose k : ℝ) * d ^ k * (1 - d) ^ (n - k)) ≤ 0 := by
  by_cases hkn : k ≤ n
  · have heq :
        ((n.choose k : ℝ) * d ^ k * (1 - d) ^ (n - k)) *
            Real.logb 2 ((n.choose k : ℝ) * d ^ k * (1 - d) ^ (n - k)) =
          -(Real.negMulLog ((n.choose k : ℝ) * d ^ k * (1 - d) ^ (n - k)) / Real.log 2) := by
      rw [Real.negMulLog_def]
      dsimp only
      rw [Real.logb]
      ring
    rw [heq, Left.neg_nonpos_iff]
    have hlog2_pos : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
    have hp_nn : 0 ≤ (n.choose k : ℝ) * d ^ k * (1 - d) ^ (n - k) :=
      mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hd0 _))
        (pow_nonneg (sub_nonneg.mpr hd1) _)
    have hp_le1 : (n.choose k : ℝ) * d ^ k * (1 - d) ^ (n - k) ≤ 1 := by
      have hsum := (add_pow d (1 - d) n).symm
      rw [add_sub_cancel, one_pow] at hsum
      have hmem : k ∈ Finset.range (n + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hkn)
      have hle := Finset.single_le_sum
        (f := fun j ↦ (n.choose j : ℝ) * d ^ j * (1 - d) ^ (n - j))
        (fun j _ ↦ mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hd0 _))
          (pow_nonneg (sub_nonneg.mpr hd1) _))
        hmem
      calc
        (n.choose k : ℝ) * d ^ k * (1 - d) ^ (n - k)
            ≤ ∑ j ∈ Finset.range (n + 1), (n.choose j : ℝ) * d ^ j * (1 - d) ^ (n - j) := hle
        _ = ∑ j ∈ Finset.range (n + 1), d ^ j * (1 - d) ^ (n - j) * (n.choose j : ℝ) := by
              refine Finset.sum_congr rfl fun j _ ↦ by ring
        _ = 1 := hsum
    exact div_nonneg (Real.negMulLog_nonneg hp_nn hp_le1) hlog2_pos.le
  · simp [Nat.choose_eq_zero_of_lt (Nat.not_le.mp hkn)]

private lemma binomialEntropyBase2_three_ge_d05 :
    (53 / 100 : ℝ) ≤ binomialEntropyBase2 3 (1 - (1 / 20 : ℝ)) := by
  have h0 := mul_logb_two_le_of_shift (x := (19 / 20 : ℝ) ^ 3)
    (by norm_num) 0 (by norm_num) (by norm_num)
  have h1 := mul_logb_two_le_of_shift (x := 3 * (1 / 20 : ℝ) * (19 / 20 : ℝ) ^ 2)
    (by norm_num) 2 (by norm_num) (by norm_num)
  rw [binomialEntropyBase2_eq_neg_sum_mul_logb]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
  have h2_np := mul_logb_term_nonpos 3 2 (d := 1 / 20) (by norm_num) (by norm_num)
  have h3_np := mul_logb_term_nonpos 3 3 (d := 1 / 20) (by norm_num) (by norm_num)
  simp only [Nat.choose] at h2_np h3_np ⊢
  norm_num at h0 h1 h2_np h3_np ⊢
  linarith

private lemma binomialEntropyBase2_three_ge_d10 :
    (90 / 100 : ℝ) ≤ binomialEntropyBase2 3 (1 - (1 / 10 : ℝ)) := by
  have h0 := mul_logb_two_le_of_shift (x := (9 / 10 : ℝ) ^ 3)
    (by norm_num) 0 (by norm_num) (by norm_num)
  have h1 := mul_logb_two_le_of_shift (x := 3 * (1 / 10 : ℝ) * (9 / 10 : ℝ) ^ 2)
    (by norm_num) 2 (by norm_num) (by norm_num)
  have h2 := mul_logb_two_le_of_shift (x := 3 * (1 / 10 : ℝ) ^ 2 * (9 / 10 : ℝ))
    (by norm_num) 5 (by norm_num) (by norm_num)
  rw [binomialEntropyBase2_eq_neg_sum_mul_logb]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
  have h3_np := mul_logb_term_nonpos 3 3 (d := 1 / 10) (by norm_num) (by norm_num)
  simp only [Nat.choose] at h3_np ⊢
  norm_num at h0 h1 h2 h3_np ⊢
  linarith

private lemma binomialEntropyBase2_three_ge_d20 :
    (118 / 100 : ℝ) ≤ binomialEntropyBase2 3 (1 - (1 / 5 : ℝ)) := by
  have h0 := mul_logb_two_le_of_shift (x := (4 / 5 : ℝ) ^ 3)
    (by norm_num) 0 (by norm_num) (by norm_num)
  have h1 := mul_logb_two_le_of_shift (x := 3 * (1 / 5 : ℝ) * (4 / 5 : ℝ) ^ 2)
    (by norm_num) 1 (by norm_num) (by norm_num)
  have h2 := mul_logb_two_le_of_shift (x := 3 * (1 / 5 : ℝ) ^ 2 * (4 / 5 : ℝ))
    (by norm_num) 3 (by norm_num) (by norm_num)
  rw [binomialEntropyBase2_eq_neg_sum_mul_logb]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
  have h3_np := mul_logb_term_nonpos 3 3 (d := 1 / 5) (by norm_num) (by norm_num)
  simp only [Nat.choose] at h3_np ⊢
  norm_num at h0 h1 h2 h3_np ⊢
  linarith

private lemma binomialEntropyBase2_five_ge_d05 :
    (70 / 100 : ℝ) ≤ binomialEntropyBase2 5 (1 - (1 / 20 : ℝ)) := by
  have h0 := mul_logb_two_le_of_shift (x := (19 / 20 : ℝ) ^ 5)
    (by norm_num) 0 (by norm_num) (by norm_num)
  have h1 := mul_logb_two_le_of_shift (x := 5 * (1 / 20 : ℝ) * (19 / 20 : ℝ) ^ 4)
    (by norm_num) 2 (by norm_num) (by norm_num)
  rw [binomialEntropyBase2_eq_neg_sum_mul_logb]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
  have h2_np := mul_logb_term_nonpos 5 2 (d := 1 / 20) (by norm_num) (by norm_num)
  have h3_np := mul_logb_term_nonpos 5 3 (d := 1 / 20) (by norm_num) (by norm_num)
  have h4_np := mul_logb_term_nonpos 5 4 (d := 1 / 20) (by norm_num) (by norm_num)
  have h5_np := mul_logb_term_nonpos 5 5 (d := 1 / 20) (by norm_num) (by norm_num)
  simp only [Nat.choose] at h2_np h3_np h4_np h5_np ⊢
  norm_num at h0 h1 h2_np h3_np h4_np h5_np ⊢
  linarith

private lemma binomialEntropyBase2_five_ge_d10 :
    (108 / 100 : ℝ) ≤ binomialEntropyBase2 5 (1 - (1 / 10 : ℝ)) := by
  have h0 := mul_logb_two_le_of_shift (x := (9 / 10 : ℝ) ^ 5)
    (by norm_num) 0 (by norm_num) (by norm_num)
  have h1 := mul_logb_two_le_of_shift (x := 5 * (1 / 10 : ℝ) * (9 / 10 : ℝ) ^ 4)
    (by norm_num) 1 (by norm_num) (by norm_num)
  have h2 := mul_logb_two_le_of_shift (x := 10 * (1 / 10 : ℝ) ^ 2 * (9 / 10 : ℝ) ^ 3)
    (by norm_num) 3 (by norm_num) (by norm_num)
  rw [binomialEntropyBase2_eq_neg_sum_mul_logb]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
  have h3_np := mul_logb_term_nonpos 5 3 (d := 1 / 10) (by norm_num) (by norm_num)
  have h4_np := mul_logb_term_nonpos 5 4 (d := 1 / 10) (by norm_num) (by norm_num)
  have h5_np := mul_logb_term_nonpos 5 5 (d := 1 / 10) (by norm_num) (by norm_num)
  simp only [Nat.choose] at h3_np h4_np h5_np ⊢
  norm_num at h0 h1 h2 h3_np h4_np h5_np ⊢
  linarith

private lemma binomialEntropyBase2_five_ge_d20 :
    (168 / 100 : ℝ) ≤ binomialEntropyBase2 5 (1 - (1 / 5 : ℝ)) := by
  have h0 := mul_logb_two_le_of_shift (x := (4 / 5 : ℝ) ^ 5)
    (by norm_num) 1 (by norm_num) (by norm_num)
  have h1 := mul_logb_two_le_of_shift (x := 5 * (1 / 5 : ℝ) * (4 / 5 : ℝ) ^ 4)
    (by norm_num) 1 (by norm_num) (by norm_num)
  have h2 := mul_logb_two_le_of_shift (x := 10 * (1 / 5 : ℝ) ^ 2 * (4 / 5 : ℝ) ^ 3)
    (by norm_num) 2 (by norm_num) (by norm_num)
  have h3 := mul_logb_two_le_of_shift (x := 10 * (1 / 5 : ℝ) ^ 3 * (4 / 5 : ℝ) ^ 2)
    (by norm_num) 4 (by norm_num) (by norm_num)
  rw [binomialEntropyBase2_eq_neg_sum_mul_logb]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
  have h4_np := mul_logb_term_nonpos 5 4 (d := 1 / 5) (by norm_num) (by norm_num)
  have h5_np := mul_logb_term_nonpos 5 5 (d := 1 / 5) (by norm_num) (by norm_num)
  simp only [Nat.choose] at h4_np h5_np ⊢
  norm_num at h0 h1 h2 h3 h4_np h5_np ⊢
  linarith

private lemma binomialEntropyBase2_ten_ge_d05 :
    (108 / 100 : ℝ) ≤ binomialEntropyBase2 10 (1 - (1 / 20 : ℝ)) := by
  have h0 := mul_logb_two_le_of_shift (x := (19 / 20 : ℝ) ^ 10)
    (by norm_num) 0 (by norm_num) (by norm_num)
  have h1 := mul_logb_two_le_of_shift (x := 10 * (1 / 20 : ℝ) * (19 / 20 : ℝ) ^ 9)
    (by norm_num) 1 (by norm_num) (by norm_num)
  have h2 := mul_logb_two_le_of_shift (x := 45 * (1 / 20 : ℝ) ^ 2 * (19 / 20 : ℝ) ^ 8)
    (by norm_num) 3 (by norm_num) (by norm_num)
  rw [binomialEntropyBase2_eq_neg_sum_mul_logb]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
  have h3_np := mul_logb_term_nonpos 10 3 (d := 1 / 20) (by norm_num) (by norm_num)
  have h4_np := mul_logb_term_nonpos 10 4 (d := 1 / 20) (by norm_num) (by norm_num)
  have h5_np := mul_logb_term_nonpos 10 5 (d := 1 / 20) (by norm_num) (by norm_num)
  have h6_np := mul_logb_term_nonpos 10 6 (d := 1 / 20) (by norm_num) (by norm_num)
  have h7_np := mul_logb_term_nonpos 10 7 (d := 1 / 20) (by norm_num) (by norm_num)
  have h8_np := mul_logb_term_nonpos 10 8 (d := 1 / 20) (by norm_num) (by norm_num)
  have h9_np := mul_logb_term_nonpos 10 9 (d := 1 / 20) (by norm_num) (by norm_num)
  have h10_np := mul_logb_term_nonpos 10 10 (d := 1 / 20) (by norm_num) (by norm_num)
  simp only [Nat.choose] at h3_np h4_np h5_np h6_np h7_np h8_np h9_np h10_np ⊢
  norm_num at h0 h1 h2 h3_np h4_np h5_np h6_np h7_np h8_np h9_np h10_np ⊢
  linarith

private lemma binomialEntropyBase2_ten_ge_d10 :
    (168 / 100 : ℝ) ≤ binomialEntropyBase2 10 (1 - (1 / 10 : ℝ)) := by
  have h0 := mul_logb_two_le_of_shift (x := (9 / 10 : ℝ) ^ 10)
    (by norm_num) 1 (by norm_num) (by norm_num)
  have h1 := mul_logb_two_le_of_shift (x := 10 * (1 / 10 : ℝ) * (9 / 10 : ℝ) ^ 9)
    (by norm_num) 1 (by norm_num) (by norm_num)
  have h2 := mul_logb_two_le_of_shift (x := 45 * (1 / 10 : ℝ) ^ 2 * (9 / 10 : ℝ) ^ 8)
    (by norm_num) 2 (by norm_num) (by norm_num)
  have h3 := mul_logb_two_le_of_shift (x := 120 * (1 / 10 : ℝ) ^ 3 * (9 / 10 : ℝ) ^ 7)
    (by norm_num) 4 (by norm_num) (by norm_num)
  rw [binomialEntropyBase2_eq_neg_sum_mul_logb]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
  have h4_np := mul_logb_term_nonpos 10 4 (d := 1 / 10) (by norm_num) (by norm_num)
  have h5_np := mul_logb_term_nonpos 10 5 (d := 1 / 10) (by norm_num) (by norm_num)
  have h6_np := mul_logb_term_nonpos 10 6 (d := 1 / 10) (by norm_num) (by norm_num)
  have h7_np := mul_logb_term_nonpos 10 7 (d := 1 / 10) (by norm_num) (by norm_num)
  have h8_np := mul_logb_term_nonpos 10 8 (d := 1 / 10) (by norm_num) (by norm_num)
  have h9_np := mul_logb_term_nonpos 10 9 (d := 1 / 10) (by norm_num) (by norm_num)
  have h10_np := mul_logb_term_nonpos 10 10 (d := 1 / 10) (by norm_num) (by norm_num)
  simp only [Nat.choose] at h4_np h5_np h6_np h7_np h8_np h9_np h10_np ⊢
  norm_num at h0 h1 h2 h3 h4_np h5_np h6_np h7_np h8_np h9_np h10_np ⊢
  linarith

private lemma binomialEntropyBase2_ten_ge_d20 :
    (202 / 100 : ℝ) ≤ binomialEntropyBase2 10 (1 - (1 / 5 : ℝ)) := by
  have h0 := mul_logb_two_le_of_shift (x := (4 / 5 : ℝ) ^ 10)
    (by norm_num) 3 (by norm_num) (by norm_num)
  have h1 := mul_logb_two_le_of_shift (x := 10 * (1 / 5 : ℝ) * (4 / 5 : ℝ) ^ 9)
    (by norm_num) 1 (by norm_num) (by norm_num)
  have h2 := mul_logb_two_le_of_shift (x := 45 * (1 / 5 : ℝ) ^ 2 * (4 / 5 : ℝ) ^ 8)
    (by norm_num) 1 (by norm_num) (by norm_num)
  have h3 := mul_logb_two_le_of_shift (x := 120 * (1 / 5 : ℝ) ^ 3 * (4 / 5 : ℝ) ^ 7)
    (by norm_num) 2 (by norm_num) (by norm_num)
  have h4 := mul_logb_two_le_of_shift (x := 210 * (1 / 5 : ℝ) ^ 4 * (4 / 5 : ℝ) ^ 6)
    (by norm_num) 3 (by norm_num) (by norm_num)
  rw [binomialEntropyBase2_eq_neg_sum_mul_logb]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
  have h5_np := mul_logb_term_nonpos 10 5 (d := 1 / 5) (by norm_num) (by norm_num)
  have h6_np := mul_logb_term_nonpos 10 6 (d := 1 / 5) (by norm_num) (by norm_num)
  have h7_np := mul_logb_term_nonpos 10 7 (d := 1 / 5) (by norm_num) (by norm_num)
  have h8_np := mul_logb_term_nonpos 10 8 (d := 1 / 5) (by norm_num) (by norm_num)
  have h9_np := mul_logb_term_nonpos 10 9 (d := 1 / 5) (by norm_num) (by norm_num)
  have h10_np := mul_logb_term_nonpos 10 10 (d := 1 / 5) (by norm_num) (by norm_num)
  simp only [Nat.choose] at h5_np h6_np h7_np h8_np h9_np h10_np ⊢
  norm_num at h0 h1 h2 h3 h4 h5_np h6_np h7_np h8_np h9_np h10_np ⊢
  linarith

private lemma logb_two_three_div_two_le_one :
    Real.logb 2 ((3 : ℝ) / ((3 : ℝ) - 1)) ≤ 1 := by
  have hle : (3 : ℝ) / ((3 : ℝ) - 1) ≤ (2 : ℝ) := by norm_num
  calc
    Real.logb 2 ((3 : ℝ) / ((3 : ℝ) - 1)) ≤ Real.logb 2 (2 : ℝ) :=
      Real.logb_le_logb_of_le (by norm_num) (by norm_num) hle
    _ = 1 := Real.logb_self_eq_one (by norm_num)

private lemma lb2_le_lbPlus_of_bin_ge {q n : ℕ} (hq : 2 ≤ q) (hq3 : q ≤ 3) (hn : 2 ≤ n)
    {d : ℝ} (hd0 : 0 ≤ d) (hd1 : d ≤ 1)
    (hbin : (n : ℝ) * d ≤ binomialEntropyBase2 n (1 - d)) :
    lb2 q d ≤ lbPlus q n d := by
  let _ : NeZero q := ⟨by omega⟩
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hsub := uniform_rate_sub_lb2 q n hq (by omega : 1 ≤ n) d hd0 hd1
  rw [exact_uniform_rate q n (by omega : 1 ≤ n) d hd0 hd1] at hsub
  have hbin_div : d ≤ binomialEntropyBase2 n (1 - d) / (n : ℝ) := by
    rw [le_div_iff₀ hn_pos]
    linarith
  have hdel_nn : 0 ≤ deltaCorrection q n d / (n : ℝ) :=
    div_nonneg (deltaCorrection_nonneg q n hd0 hd1) hn_pos.le
  have hlog_le : Real.logb 2 ((q : ℝ) / ((q : ℝ) - 1)) ≤ 1 := by
    interval_cases q
    · have h2 : ((2 : ℕ) : ℝ) / (((2 : ℕ) : ℝ) - 1) = 2 := by norm_num
      rw [h2]
      exact (Real.logb_self_eq_one (by norm_num)).le
    · exact logb_two_three_div_two_le_one
  have hmul_le : d * Real.logb 2 ((q : ℝ) / ((q : ℝ) - 1)) ≤ d := by nlinarith
  linarith

private lemma tableRowOrdering_of_bin_ge {q n : ℕ} (hq : 2 ≤ q) (hq3 : q ≤ 3) (hn : 2 ≤ n)
    {d : ℝ} (hd0 : 0 < d) (hd1 : d < 1)
    (hbin : (n : ℝ) * d ≤ binomialEntropyBase2 n (1 - d)) :
    tableRowOrdering q n d hd0.le hd1.le := by
  have hs := tightened_capacity_sandwich q n hq hn d hd0 hd1
  exact ⟨lb1_le_lb2 q hq d hd0.le,
    lb2_le_lbPlus_of_bin_ge hq hq3 hn hd0.le hd1.le hbin,
    hs.1, hs.2.1⟩

/-- The analytical capacity sandwich ordering
$\mathrm{LB}_1(q, d) \le \mathrm{LB}_2(q, d) \le \mathrm{LB}^+(q, n, d) \le C_{q,n}(d) \le
\mathrm{UB}(q, d)$ holds across all $18$ parameter triples
$(q, n, d) \in \{2, 3\} \times \{3, 5, 10\} \times \{0.05, 0.10, 0.20\}$ in Section 5 Table
`tab:compare`. -/
theorem table_compare_ordering :
    (∀ q ∈ ({2, 3} : Finset ℕ),
      tableRowOrdering q 3 (1 / 20) (by norm_num) (by norm_num) ∧
      tableRowOrdering q 3 (1 / 10) (by norm_num) (by norm_num) ∧
      tableRowOrdering q 3 (1 / 5) (by norm_num) (by norm_num) ∧
      tableRowOrdering q 5 (1 / 20) (by norm_num) (by norm_num) ∧
      tableRowOrdering q 5 (1 / 10) (by norm_num) (by norm_num) ∧
      tableRowOrdering q 5 (1 / 5) (by norm_num) (by norm_num) ∧
      tableRowOrdering q 10 (1 / 20) (by norm_num) (by norm_num) ∧
      tableRowOrdering q 10 (1 / 10) (by norm_num) (by norm_num) ∧
      tableRowOrdering q 10 (1 / 5) (by norm_num) (by norm_num)) := by
  intro q hq
  simp only [Finset.mem_insert, Finset.mem_singleton] at hq
  rcases hq with rfl | rfl <;>
    refine ⟨
      tableRowOrdering_of_bin_ge (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
        (by have := binomialEntropyBase2_three_ge_d05; norm_num at this ⊢; linarith),
      tableRowOrdering_of_bin_ge (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
        (by have := binomialEntropyBase2_three_ge_d10; norm_num at this ⊢; linarith),
      tableRowOrdering_of_bin_ge (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
        (by have := binomialEntropyBase2_three_ge_d20; norm_num at this ⊢; linarith),
      tableRowOrdering_of_bin_ge (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
        (by have := binomialEntropyBase2_five_ge_d05; norm_num at this ⊢; linarith),
      tableRowOrdering_of_bin_ge (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
        (by have := binomialEntropyBase2_five_ge_d10; norm_num at this ⊢; linarith),
      tableRowOrdering_of_bin_ge (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
        (by have := binomialEntropyBase2_five_ge_d20; norm_num at this ⊢; linarith),
      tableRowOrdering_of_bin_ge (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
        (by have := binomialEntropyBase2_ten_ge_d05; norm_num at this ⊢; linarith),
      tableRowOrdering_of_bin_ge (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
        (by have := binomialEntropyBase2_ten_ge_d10; norm_num at this ⊢; linarith),
      tableRowOrdering_of_bin_ge (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
        (by have := binomialEntropyBase2_ten_ge_d20; norm_num at this ⊢; linarith)⟩

private lemma lb2_two_eq_add_logb (d : ℝ) :
    lb2 2 d = 1 - binEntropyBase2 d := by
  rw [lb2_def]
  have hlog2 : Real.logb 2 ((2 : ℕ) : ℝ) = 1 := by simp
  have hlog1 : Real.logb 2 (((2 : ℕ) : ℝ) - 1) = 0 := by norm_num
  rw [hlog2, hlog1]
  ring

private lemma km_sub_lb2_two (d : ℝ) :
    kanoriaMontanariKM d - lb2 2 d =
      -((1 - d) * Real.logb 2 (1 - d)) - (115416 / 100000 : ℝ) * d +
        (167815 / 100000 : ℝ) * d ^ 2 := by
  rw [kanoriaMontanariKM_def, lb2_two_eq_add_logb, binEntropyBase2_eq_logb]
  ring

private lemma km_bounds_of_shift {d : ℝ} (hd1 : d < 1) (m : ℕ)
    (hr_lo : (1 / 2 : ℝ) ≤ (2 : ℝ) ^ m * (1 - d)) (hr_hi : (2 : ℝ) ^ m * (1 - d) ≤ 1)
    (h_lo : 0 ≤ (1 - d) * ((m : ℝ) + (1 - (2 : ℝ) ^ m * (1 - d)) / (0.6931471808 : ℝ)) -
      (115416 / 100000 : ℝ) * d + (167815 / 100000 : ℝ) * d ^ 2)
    (h_hi : (1 - d) * ((m : ℝ) + ((2 : ℝ) ^ m * (1 - d))⁻¹ * (1 - (2 : ℝ) ^ m * (1 - d)) /
      (0.6931471803 : ℝ)) - (115416 / 100000 : ℝ) * d +
      (167815 / 100000 : ℝ) * d ^ 2 ≤ (3 / 4 : ℝ) * d) :
    lb2 2 d ≤ kanoriaMontanariKM d ∧ kanoriaMontanariKM d - lb2 2 d ≤ (3 / 4 : ℝ) * d := by
  have h1d_pos : 0 < 1 - d := sub_pos.mpr hd1
  have hge := mul_logb_two_le_of_shift h1d_pos m hr_lo hr_hi
  have hle := mul_logb_two_ge_of_shift h1d_pos m hr_lo hr_hi
  have hsub := km_sub_lb2_two d
  exact ⟨by linarith, by linarith⟩

private lemma binary_km_row_of_bounds {n : ℕ} (hn : 2 ≤ n) {d : ℝ} (hd0 : 0 < d) (hd1 : d < 1)
    (hkm_lo : lb2 2 d ≤ kanoriaMontanariKM d)
    (hkm_hi : kanoriaMontanariKM d - lb2 2 d ≤ (3 / 4 : ℝ) * d)
    (hbin : (7 / 4 : ℝ) * (n : ℝ) * d ≤ binomialEntropyBase2 n (1 - d) + deltaCorrection 2 n d) :
    lb1 2 d ≤ lb2 2 d ∧
      lb2 2 d ≤ kanoriaMontanariKM d ∧
      kanoriaMontanariKM d ≤ lbPlus 2 n d := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hsub := uniform_rate_sub_lb2 2 n (by decide) (by omega : 1 ≤ n) d hd0.le hd1.le
  rw [exact_uniform_rate 2 n (by omega : 1 ≤ n) d hd0.le hd1.le] at hsub
  have hsum_div : (7 / 4 : ℝ) * d ≤
      binomialEntropyBase2 n (1 - d) / (n : ℝ) + deltaCorrection 2 n d / (n : ℝ) := by
    rw [← add_div, le_div_iff₀ hn_pos]
    linarith
  have hlog2 : Real.logb 2 (((2 : ℕ) : ℝ) / (((2 : ℕ) : ℝ) - 1)) = 1 := by
    have h2 : ((2 : ℕ) : ℝ) / (((2 : ℕ) : ℝ) - 1) = 2 := by norm_num
    rw [h2]
    exact Real.logb_self_eq_one (by norm_num)
  rw [hlog2, mul_one] at hsub
  exact ⟨lb1_le_lb2 2 (by decide) d hd0.le, hkm_lo, by linarith⟩

/-- Across the binary parameter triples in Table `tab:compare`, the Kanoria–Montanari expansion
satisfies $\mathrm{LB}_1(2, d) \le \mathrm{LB}_2(2, d) \le \mathrm{KM}(d)$ for all
$d \in \{0.05, 0.10, 0.20\}$ and $\mathrm{KM}(d) \le \mathrm{LB}^+(2, n, d)$ for all
$(n, d) \in (\{3, 5\} \times \{0.05, 0.10, 0.20\}) \cup (\{10\} \times \{0.05, 0.10\})$. -/
theorem table_compare_km_ordering :
    (∀ d ∈ ({(1 / 20 : ℝ), (1 / 10 : ℝ), (1 / 5 : ℝ)} : Finset ℝ),
      lb1 2 d ≤ lb2 2 d ∧ lb2 2 d ≤ kanoriaMontanariKM d) ∧
    (∀ n ∈ ({3, 5} : Finset ℕ),
      kanoriaMontanariKM (1 / 20) ≤ lbPlus 2 n (1 / 20) ∧
      kanoriaMontanariKM (1 / 10) ≤ lbPlus 2 n (1 / 10) ∧
      kanoriaMontanariKM (1 / 5) ≤ lbPlus 2 n (1 / 5)) ∧
    (kanoriaMontanariKM (1 / 20) ≤ lbPlus 2 10 (1 / 20) ∧
      kanoriaMontanariKM (1 / 10) ≤ lbPlus 2 10 (1 / 10)) := by
  have hkm05 := km_bounds_of_shift (d := 1 / 20) (by norm_num) 0
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hkm10 := km_bounds_of_shift (d := 1 / 10) (by norm_num) 0
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hkm20 := km_bounds_of_shift (d := 1 / 5) (by norm_num) 0
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨?_, ?_, ?_⟩
  · intro d hd
    simp only [Finset.mem_insert, Finset.mem_singleton] at hd
    rcases hd with rfl | rfl | rfl
    · exact ⟨lb1_le_lb2 2 (by decide) _ (by norm_num), hkm05.1⟩
    · exact ⟨lb1_le_lb2 2 (by decide) _ (by norm_num), hkm10.1⟩
    · exact ⟨lb1_le_lb2 2 (by decide) _ (by norm_num), hkm20.1⟩
  · intro n hn
    simp only [Finset.mem_insert, Finset.mem_singleton] at hn
    rcases hn with rfl | rfl
    · exact ⟨
        (binary_km_row_of_bounds (by decide) (by norm_num) (by norm_num) hkm05.1 hkm05.2
          (by have := binomialEntropyBase2_three_ge_d05
              have hd := deltaCorrection_nonneg 2 3 (d := 1 / 20) (by norm_num) (by norm_num)
              norm_num at this ⊢; linarith)).2.2,
        (binary_km_row_of_bounds (by decide) (by norm_num) (by norm_num) hkm10.1 hkm10.2
          (by have := binomialEntropyBase2_three_ge_d10
              have hd := deltaCorrection_nonneg 2 3 (d := 1 / 10) (by norm_num) (by norm_num)
              norm_num at this ⊢; linarith)).2.2,
        (binary_km_row_of_bounds (by decide) (by norm_num) (by norm_num) hkm20.1 hkm20.2
          (by have := binomialEntropyBase2_three_ge_d20
              have hd := deltaCorrection_nonneg 2 3 (d := 1 / 5) (by norm_num) (by norm_num)
              norm_num at this ⊢; linarith)).2.2⟩
    · exact ⟨
        (binary_km_row_of_bounds (by decide) (by norm_num) (by norm_num) hkm05.1 hkm05.2
          (by have := binomialEntropyBase2_five_ge_d05
              have hd := deltaCorrection_nonneg 2 5 (d := 1 / 20) (by norm_num) (by norm_num)
              norm_num at this ⊢; linarith)).2.2,
        (binary_km_row_of_bounds (by decide) (by norm_num) (by norm_num) hkm10.1 hkm10.2
          (by have := binomialEntropyBase2_five_ge_d10
              have hd := deltaCorrection_nonneg 2 5 (d := 1 / 10) (by norm_num) (by norm_num)
              norm_num at this ⊢; linarith)).2.2,
        (binary_km_row_of_bounds (by decide) (by norm_num) (by norm_num) hkm20.1 hkm20.2
          (by have := binomialEntropyBase2_five_ge_d20
              have hd := deltaCorrection_ge_two_mul_div (q := 2) (n := 5)
                (by decide) (by decide) (d := 1 / 5) (by norm_num) (by norm_num)
              norm_num at this hd ⊢; linarith)).2.2⟩
  · exact ⟨
      (binary_km_row_of_bounds (by decide) (by norm_num) (by norm_num) hkm05.1 hkm05.2
        (by have := binomialEntropyBase2_ten_ge_d05
            have hd := deltaCorrection_nonneg 2 10 (d := 1 / 20) (by norm_num) (by norm_num)
            norm_num at this ⊢; linarith)).2.2,
      (binary_km_row_of_bounds (by decide) (by norm_num) (by norm_num) hkm10.1 hkm10.2
        (by have := binomialEntropyBase2_ten_ge_d10
            have hd := deltaCorrection_ge_two_mul_div (q := 2) (n := 10)
              (by decide) (by decide) (d := 1 / 10) (by norm_num) (by norm_num)
            norm_num at this hd ⊢; linarith)).2.2⟩

end TableCompareVerification

end Papers.arxiv_2607_19559

end
