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

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-!
# Adaptive Parameter Schedule Properties for OptMuon

Formalization of the running-maximum corrected AdaGrad-Norm coefficient sequence $\rho_t$ and its
variation and ratio inequalities from Section 4 and Appendix B of Ganzhao Yuan, *OptMuon:
Closed-Loop Orthogonalized Momentum Methods for Stochastic Optimization with Zero-Noise Optimality*
(`arXiv:2606.08783`, v1).

## Main declarations

* `Papers.arxiv_2606_08783.runningMaxSq`, `Papers.arxiv_2606_08783.runningSumSq`,
  `Papers.arxiv_2606_08783.rho`: the trajectory quantities
  $\mathfrak{N}_t := \max_{1 \le i \le t} g_i^2$, $\mathfrak{G}_t := \sum_{i=1}^t g_i^2$, and
  $\rho_t := \bigl(\frac{1 + \mathfrak{N}_t}{1 + \mathfrak{G}_t}\bigr)^q$ with $\rho_0 = 1$.
* `Papers.arxiv_2606_08783.inv_rho_sub_inv_rho_le`: $\rho_t^{-1} - \rho_{t-1}^{-1} \le q$.
* `Papers.arxiv_2606_08783.rho_prev_div_rho_le`: $\rho_{t-1} / \rho_t \le 2^q$.
* `Papers.arxiv_2606_08783.one_sub_rho_mul_sqrt_ratio_le`:
  $(1 - \rho_t)\sqrt{\rho_{t-1}/\rho_t} \le 1 - (1 - q)\rho_t$.
* `Papers.arxiv_2606_08783.rho_div_rho_le`: $\rho_T / \rho_t \le (1 + \mathfrak{N}_T)^q$.
* `Papers.arxiv_2606_08783.sum_posPart_rho_sub_le`:
  $\sum_{t=0}^{T-1} \max(0, \rho_t - \rho_{t+1}) \le 2 \ln(e + \mathfrak{N}_T)$.
* `Papers.arxiv_2606_08783.sum_abs_rho_ratio_sub_one_le`:
  $\sum_{t=0}^{T} |\rho_{t-1}/\rho_t - 1| \le 4 \ln(1 + \mathfrak{G}_T)$.

## Source correspondence

* `eq:alpha:update` (`main.tex:487-492`): `runningMaxSq`, `runningSumSq`, `rho`.
* `lemma:prop:para` (`main.tex:497-511`, proof at `main.tex:1072-1165`):
  `inv_rho_sub_inv_rho_le`, `rho_prev_div_rho_le`, `one_sub_rho_mul_sqrt_ratio_le`,
  `rho_div_rho_le`, `sum_posPart_rho_sub_le`, `sum_abs_rho_ratio_sub_one_le`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2606_08783

open Finset

/-! ### 1. Running Maximum, Cumulative Energy, and Parameter Sequence $\rho_t$ -/

/-- Running maximum of squared norms $\mathfrak{N}_t := \max_{1 \le i \le t} g_i^2$, with
$\mathfrak{N}_0 := 0$. -/
def runningMaxSq (g : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | t + 1 => max (runningMaxSq g t) (g (t + 1) ^ 2)

/-- Cumulative squared norm energy $\mathfrak{G}_t := \sum_{i=1}^t g_i^2$, with
$\mathfrak{G}_0 := 0$. -/
def runningSumSq (g : ℕ → ℝ) (t : ℕ) : ℝ :=
  ∑ i ∈ Icc 1 t, g i ^ 2

/-- Adaptive parameter sequence
$\rho_t := \bigl(\frac{1 + \mathfrak{N}_t}{1 + \mathfrak{G}_t}\bigr)^q$ with $\rho_0 = 1$. -/
noncomputable def rho (g : ℕ → ℝ) (q : ℝ) (t : ℕ) : ℝ :=
  ((1 + runningMaxSq g t) / (1 + runningSumSq g t)) ^ q

theorem runningSumSq_def (g : ℕ → ℝ) (t : ℕ) :
    runningSumSq g t = ∑ i ∈ Icc 1 t, g i ^ 2 := by rfl

theorem rho_def (g : ℕ → ℝ) (q : ℝ) (t : ℕ) :
    rho g q t = ((1 + runningMaxSq g t) / (1 + runningSumSq g t)) ^ q := by rfl

@[simp, grind =]
theorem runningMaxSq_zero (g : ℕ → ℝ) : runningMaxSq g 0 = 0 := by rfl

@[simp, grind =]
theorem runningMaxSq_succ (g : ℕ → ℝ) (t : ℕ) :
    runningMaxSq g (t + 1) = max (runningMaxSq g t) (g (t + 1) ^ 2) := by rfl

@[simp, grind =]
theorem runningSumSq_zero (g : ℕ → ℝ) : runningSumSq g 0 = 0 := by
  simp [runningSumSq]

theorem runningSumSq_succ (g : ℕ → ℝ) (t : ℕ) :
    runningSumSq g (t + 1) = runningSumSq g t + g (t + 1) ^ 2 := by
  have hIcc : Icc 1 (t + 1) = insert (t + 1) (Icc 1 t) := by
    ext x; simp only [mem_Icc, mem_insert]; omega
  simp only [runningSumSq, hIcc, Finset.sum_insert (by simp : t + 1 ∉ Icc 1 t)]
  ring

@[simp, grind =]
theorem rho_zero (g : ℕ → ℝ) (q : ℝ) : rho g q 0 = 1 := by
  simp [rho]

theorem runningMaxSq_nonneg (g : ℕ → ℝ) (t : ℕ) : 0 ≤ runningMaxSq g t := by
  induction t with
  | zero => simp
  | succ k ih => exact le_max_of_le_left ih

theorem runningMaxSq_mono (g : ℕ → ℝ) {s t : ℕ} (hst : s ≤ t) :
    runningMaxSq g s ≤ runningMaxSq g t := by
  induction t with
  | zero =>
    obtain rfl : s = 0 := by omega
    exact le_rfl
  | succ k ih =>
    rcases Nat.eq_or_lt_of_le hst with rfl | hlt
    · exact le_rfl
    · exact (ih (Nat.lt_succ_iff.mp hlt)).trans (le_max_left _ _)

theorem sq_le_runningMaxSq (g : ℕ → ℝ) {i t : ℕ} (hi1 : 1 ≤ i) (hit : i ≤ t) :
    g i ^ 2 ≤ runningMaxSq g t := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hi1
  have h1 : g (k + 1) ^ 2 ≤ runningMaxSq g (k + 1) := le_max_right _ _
  exact h1.trans (runningMaxSq_mono g hit)

/-- Upper bound on `runningMaxSq g t` from pointwise bounds on `1..t`. -/
theorem runningMaxSq_le {g : ℕ → ℝ} {B : ℝ} (hB0 : 0 ≤ B) {t : ℕ}
    (h : ∀ i, 1 ≤ i → i ≤ t → g i ^ 2 ≤ B) : runningMaxSq g t ≤ B := by
  induction t with
  | zero => simp [hB0]
  | succ k ih =>
    rw [runningMaxSq_succ]
    exact max_le (ih fun i hi1 hik ↦ h i hi1 (hik.trans (Nat.le_succ k)))
      (h (k + 1) (by omega) le_rfl)

theorem runningSumSq_nonneg (g : ℕ → ℝ) (t : ℕ) : 0 ≤ runningSumSq g t :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

theorem runningSumSq_mono (g : ℕ → ℝ) {s t : ℕ} (hst : s ≤ t) :
    runningSumSq g s ≤ runningSumSq g t :=
  Finset.sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc_right hst) fun _ _ _ ↦ sq_nonneg _

/-- Upper bound `runningSumSq g t ≤ t * B` from pointwise bounds on `1..t`. -/
theorem runningSumSq_le_mul {g : ℕ → ℝ} {B : ℝ} {t : ℕ}
    (h : ∀ i, 1 ≤ i → i ≤ t → g i ^ 2 ≤ B) : runningSumSq g t ≤ (t : ℝ) * B := by
  have hsum : ∑ i ∈ Icc 1 t, g i ^ 2 ≤ ∑ _ ∈ Icc 1 t, B :=
    Finset.sum_le_sum fun i hi ↦ h i (Finset.mem_Icc.mp hi).1 (Finset.mem_Icc.mp hi).2
  have hcard : (Icc 1 t).card = t := by simp [Nat.card_Icc]
  simpa only [runningSumSq, Finset.sum_const, nsmul_eq_mul, hcard] using hsum

theorem runningMaxSq_le_runningSumSq (g : ℕ → ℝ) (t : ℕ) :
    runningMaxSq g t ≤ runningSumSq g t := by
  induction t with
  | zero => simp
  | succ k ih =>
    rw [runningMaxSq_succ, runningSumSq_succ]
    refine max_le (by linarith [sq_nonneg (g (k + 1))]) ?_
    linarith [runningSumSq_nonneg g k]

theorem rho_pos (g : ℕ → ℝ) (q : ℝ) (t : ℕ) : 0 < rho g q t := by
  have h1 : 0 < 1 + runningMaxSq g t := by linarith [runningMaxSq_nonneg g t]
  have h2 : 0 < 1 + runningSumSq g t := by linarith [runningSumSq_nonneg g t]
  exact Real.rpow_pos_of_pos (div_pos h1 h2) q

theorem rho_le_one (g : ℕ → ℝ) {q : ℝ} (hq : 0 ≤ q) (t : ℕ) : rho g q t ≤ 1 := by
  have hnum : 0 ≤ 1 + runningMaxSq g t := by linarith [runningMaxSq_nonneg g t]
  have hden : 0 < 1 + runningSumSq g t := by linarith [runningSumSq_nonneg g t]
  have hdiv : (1 + runningMaxSq g t) / (1 + runningSumSq g t) ≤ 1 :=
    (div_le_one hden).mpr (by linarith [runningMaxSq_le_runningSumSq g t])
  exact Real.rpow_le_one (div_nonneg hnum hden.le) hdiv hq

/-- Upper bound `(rho g q t)⁻¹ ≤ (1 + runningSumSq g t) ^ q` for `q ≥ 0`. -/
theorem inv_rho_le_rpow_one_add_runningSumSq (g : ℕ → ℝ) {q : ℝ} (hq : 0 ≤ q) (t : ℕ) :
    (rho g q t)⁻¹ ≤ (1 + runningSumSq g t) ^ q := by
  have h1 : 1 ≤ 1 + runningMaxSq g t := by linarith [runningMaxSq_nonneg g t]
  have h2 : 0 < 1 + runningSumSq g t := by linarith [runningSumSq_nonneg g t]
  rw [rho, ← Real.inv_rpow (div_pos (by linarith) h2).le, inv_div]
  exact Real.rpow_le_rpow (div_nonneg h2.le (by linarith)) (div_le_self h2.le h1) hq

/-! ### 2. Auxiliary Ratio $u_t = \frac{1 + \mathfrak{G}_t}{1 + \mathfrak{N}_t}$ -/

private noncomputable def uRatio (g : ℕ → ℝ) (t : ℕ) : ℝ :=
  (1 + runningSumSq g t) / (1 + runningMaxSq g t)

private lemma one_le_uRatio (g : ℕ → ℝ) (t : ℕ) : 1 ≤ uRatio g t := by
  have hden : 0 < 1 + runningMaxSq g t := by linarith [runningMaxSq_nonneg g t]
  rw [uRatio, one_le_div hden]
  linarith [runningMaxSq_le_runningSumSq g t]

private lemma inv_rho_eq_uRatio_rpow (g : ℕ → ℝ) (q : ℝ) (t : ℕ) :
    (rho g q t)⁻¹ = (uRatio g t) ^ q := by
  have h1 : 0 < 1 + runningMaxSq g t := by linarith [runningMaxSq_nonneg g t]
  have h2 : 0 < 1 + runningSumSq g t := by linarith [runningSumSq_nonneg g t]
  rw [rho, uRatio, ← Real.inv_rpow (div_pos h1 h2).le, inv_div]

private lemma uRatio_succ_sub_le_one (g : ℕ → ℝ) (t : ℕ) :
    uRatio g (t + 1) - uRatio g t ≤ 1 := by
  have hNt : 0 < 1 + runningMaxSq g t := by linarith [runningMaxSq_nonneg g t]
  have hGt : 0 ≤ 1 + runningSumSq g t := by linarith [runningSumSq_nonneg g t]
  have hg : 0 ≤ g (t + 1) ^ 2 := sq_nonneg _
  rw [uRatio, uRatio, runningSumSq_succ, runningMaxSq_succ]
  by_cases hcase : g (t + 1) ^ 2 ≤ runningMaxSq g t
  · rw [max_eq_left hcase]
    have heq : (1 + (runningSumSq g t + g (t + 1) ^ 2)) / (1 + runningMaxSq g t) -
        (1 + runningSumSq g t) / (1 + runningMaxSq g t) =
        g (t + 1) ^ 2 / (1 + runningMaxSq g t) := by ring
    rw [heq]
    exact (div_le_one hNt).mpr (by linarith)
  · push Not at hcase
    rw [max_eq_right hcase.le]
    have hgt1 : 0 < 1 + g (t + 1) ^ 2 := by linarith
    rw [div_sub_div _ _ hgt1.ne' hNt.ne', div_le_one (mul_pos hgt1 hNt)]
    nlinarith

private lemma uRatio_le_one_add (g : ℕ → ℝ) (t : ℕ) : uRatio g t ≤ 1 + (t : ℝ) := by
  induction t with
  | zero => simp [uRatio]
  | succ k ih =>
    push_cast
    linarith [uRatio_succ_sub_le_one g k]

/-- Trajectory-independent step bound `(rho g q t)⁻¹ ≤ (1 + t) ^ q` for `q ≥ 0`. -/
theorem inv_rho_le_rpow_one_add_nat (g : ℕ → ℝ) {q : ℝ} (hq : 0 ≤ q) (t : ℕ) :
    (rho g q t)⁻¹ ≤ (1 + (t : ℝ)) ^ q := by
  rw [inv_rho_eq_uRatio_rpow]
  exact Real.rpow_le_rpow (by linarith [one_le_uRatio g t]) (uRatio_le_one_add g t) hq

private lemma uRatio_succ_div_le_two (g : ℕ → ℝ) (t : ℕ) :
    uRatio g (t + 1) / uRatio g t ≤ 2 := by
  have h1 : 1 ≤ uRatio g t := one_le_uRatio g t
  have hpos : 0 < uRatio g t := by linarith
  rw [div_le_iff₀ hpos]
  linarith [uRatio_succ_sub_le_one g t]

/-! ### 3. Lemma 4.1 (`lemma:prop:para`) -/

private lemma rpow_sub_rpow_le_of_sub_le_one {u v q : ℝ} (hu : 1 ≤ u) (hv : 1 ≤ v)
    (huv : v - u ≤ 1) (hq0 : 0 < q) (hq1 : q < 1) :
    v ^ q - u ^ q ≤ q := by
  by_cases hle : v ≤ u
  · have : v ^ q ≤ u ^ q := Real.rpow_le_rpow (by linarith) hle hq0.le
    linarith
  · push Not at hle
    have huv_pos : 0 < v - u := sub_pos.mpr hle
    have hbern : (v / u) ^ q ≤ 1 + q * (v / u - 1) := by
      have h1 : 0 ≤ v / u - 1 := by
        rw [sub_nonneg, one_le_div (by linarith)]; exact hle.le
      have h2 := rpow_one_add_le_one_add_mul_self (s := v / u - 1) (by linarith) hq0.le hq1.le
      simpa only [add_sub_cancel, mul_comm (v / u - 1) q] using h2
    have huq : 0 < u ^ q := Real.rpow_pos_of_pos (by linarith) q
    have huq_le : u ^ q ≤ u := by
      calc u ^ q ≤ u ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hu hq1.le
        _ = u := Real.rpow_one u
    have hdiv_eq : (v / u) ^ q = v ^ q / u ^ q := Real.div_rpow (by linarith) (by linarith) q
    rw [hdiv_eq] at hbern
    have hmul := mul_le_mul_of_nonneg_right hbern huq.le
    rw [div_mul_cancel₀ _ huq.ne'] at hmul
    have hu_pos : 0 < u := by linarith
    have hlin : q * (v / u - 1) * u ^ q = q * (v - u) * (u ^ q / u) := by
      field_simp [hu_pos.ne']
    have h1 : q * (v - u) * (u ^ q / u) ≤ q * 1 * 1 := by
      refine mul_le_mul (mul_le_mul_of_nonneg_left huv hq0.le)
        ((div_le_one hu_pos).mpr huq_le) (by positivity) (by positivity)
    nlinarith

/-- For `q ∈ (0, 1)` and `t ≥ 1`, `(rho g q t)⁻¹ - (rho g q (t - 1))⁻¹ ≤ q`. -/
theorem inv_rho_sub_inv_rho_le (g : ℕ → ℝ) {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    {t : ℕ} (ht : 1 ≤ t) :
    (rho g q t)⁻¹ - (rho g q (t - 1))⁻¹ ≤ q := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' ht
  simp only [Nat.add_sub_cancel]
  rw [inv_rho_eq_uRatio_rpow, inv_rho_eq_uRatio_rpow]
  exact rpow_sub_rpow_le_of_sub_le_one (one_le_uRatio g k) (one_le_uRatio g (k + 1))
    (uRatio_succ_sub_le_one g k) hq0 hq1

/-- For `q ≥ 0` and `t ≥ 1`, `rho g q (t - 1) / rho g q t ≤ (2 : ℝ) ^ q`. -/
theorem rho_prev_div_rho_le (g : ℕ → ℝ) {q : ℝ} (hq0 : 0 ≤ q) {t : ℕ} (ht : 1 ≤ t) :
    rho g q (t - 1) / rho g q t ≤ (2 : ℝ) ^ q := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' ht
  simp only [Nat.add_sub_cancel]
  have hpos_k : 0 < uRatio g k := by linarith [one_le_uRatio g k]
  have hpos_k1 : 0 < uRatio g (k + 1) := by linarith [one_le_uRatio g (k + 1)]
  rw [div_eq_mul_inv, ← inv_inv (rho g q k), inv_rho_eq_uRatio_rpow, inv_rho_eq_uRatio_rpow,
    inv_mul_eq_div, ← Real.div_rpow hpos_k1.le hpos_k.le]
  exact Real.rpow_le_rpow (div_nonneg hpos_k1.le hpos_k.le) (uRatio_succ_div_le_two g k) hq0

/-- For `q ∈ (0, 1)` and `t ≥ 1`,
`(1 - rho g q t) * Real.sqrt (rho g q (t - 1) / rho g q t) ≤ 1 - (1 - q) * rho g q t`. -/
theorem one_sub_rho_mul_sqrt_ratio_le (g : ℕ → ℝ) {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    {t : ℕ} (ht : 1 ≤ t) :
    (1 - rho g q t) * Real.sqrt (rho g q (t - 1) / rho g q t) ≤ 1 - (1 - q) * rho g q t := by
  set r := rho g q t
  set r_prev := rho g q (t - 1)
  have hr_pos : 0 < r := rho_pos g q t
  have hr_le : r ≤ 1 := rho_le_one g hq0.le t
  have hrp_pos : 0 < r_prev := rho_pos g q (t - 1)
  have hinv : r⁻¹ - r_prev⁻¹ ≤ q := inv_rho_sub_inv_rho_le g hq0 hq1 ht
  have hden : 0 < 1 - q * r := by nlinarith
  have hratio : r_prev / r ≤ 1 / (1 - q * r) := by
    rw [div_le_div_iff₀ hr_pos hden, one_mul]
    have hmul : r * r_prev * (r⁻¹ - r_prev⁻¹) ≤ r * r_prev * q :=
      mul_le_mul_of_nonneg_left hinv (mul_pos hr_pos hrp_pos).le
    have heq : r * r_prev * (r⁻¹ - r_prev⁻¹) = r_prev - r := by
      field_simp [hr_pos.ne', hrp_pos.ne']
    linarith
  have hsqrt_le : Real.sqrt (r_prev / r) ≤ 1 / (1 - q * r) := by
    have h1 : Real.sqrt (r_prev / r) ≤ Real.sqrt (1 / (1 - q * r)) := Real.sqrt_le_sqrt hratio
    have h2 : Real.sqrt (1 / (1 - q * r)) ≤ 1 / (1 - q * r) := by
      have hge1 : 1 ≤ 1 / (1 - q * r) := (one_le_div hden).mpr (by nlinarith)
      have hsq : 1 / (1 - q * r) ≤ (1 / (1 - q * r)) ^ 2 := by nlinarith
      calc Real.sqrt (1 / (1 - q * r)) ≤ Real.sqrt ((1 / (1 - q * r)) ^ 2) :=
            Real.sqrt_le_sqrt hsq
        _ = 1 / (1 - q * r) := Real.sqrt_sq (by positivity)
    exact h1.trans h2
  have hmul : (1 - r) * Real.sqrt (r_prev / r) ≤ (1 - r) / (1 - q * r) := by
    have h := mul_le_mul_of_nonneg_left hsqrt_le (sub_nonneg.mpr hr_le)
    simpa only [mul_one_div] using h
  have hdiv : (1 - r) / (1 - q * r) ≤ 1 - (1 - q) * r := by
    rw [div_le_iff₀ hden]
    nlinarith [sq_nonneg r, show (0 : ℝ) ≤ q * (1 - q) by nlinarith]
  exact hmul.trans hdiv

/-- For `q ≥ 0` and `t ≤ T`, `rho g q T / rho g q t ≤ (1 + runningMaxSq g T) ^ q`. -/
theorem rho_div_rho_le (g : ℕ → ℝ) {q : ℝ} (hq : 0 ≤ q) {t T : ℕ} (htT : t ≤ T) :
    rho g q T / rho g q t ≤ (1 + runningMaxSq g T) ^ q := by
  have hNT : 0 < 1 + runningMaxSq g T := by linarith [runningMaxSq_nonneg g T]
  have hNt : 1 ≤ 1 + runningMaxSq g t := by linarith [runningMaxSq_nonneg g t]
  have hGT : 0 < 1 + runningSumSq g T := by linarith [runningSumSq_nonneg g T]
  have hGt : 0 < 1 + runningSumSq g t := by linarith [runningSumSq_nonneg g t]
  have hG_le : 1 + runningSumSq g t ≤ 1 + runningSumSq g T := by
    linarith [runningSumSq_mono g htT]
  rw [rho, rho, ← Real.div_rpow (div_nonneg hNT.le hGT.le) (div_pos (by linarith) hGt).le]
  refine Real.rpow_le_rpow (by positivity) ?_ hq
  rw [div_div_div_eq]
  have hnum : (1 + runningMaxSq g T) * (1 + runningSumSq g t) ≤
      (1 + runningMaxSq g T) * (1 + runningSumSq g T) :=
    mul_le_mul_of_nonneg_left hG_le hNT.le
  calc (1 + runningMaxSq g T) * (1 + runningSumSq g t) /
        ((1 + runningSumSq g T) * (1 + runningMaxSq g t))
      ≤ (1 + runningMaxSq g T) * (1 + runningSumSq g T) /
          ((1 + runningSumSq g T) * (1 + runningMaxSq g t)) :=
        div_le_div_of_nonneg_right hnum (mul_pos hGT (by linarith)).le
    _ = (1 + runningMaxSq g T) / (1 + runningMaxSq g t) := by
        field_simp [hGT.ne', (by linarith : (1 + runningMaxSq g t) ≠ 0)]
    _ ≤ (1 + runningMaxSq g T) / 1 := div_le_div_of_nonneg_left hNT.le zero_lt_one hNt
    _ = 1 + runningMaxSq g T := div_one _

/-- For `q ∈ [0, 1]` and `T : ℕ`,
`∑ t ∈ range T, max 0 (rho g q t - rho g q (t + 1)) ≤`
`2 * Real.log (Real.exp 1 + runningMaxSq g T)`. -/
theorem sum_posPart_rho_sub_le (g : ℕ → ℝ) {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (T : ℕ) :
    ∑ t ∈ range T, max 0 (rho g q t - rho g q (t + 1)) ≤
      2 * Real.log (Real.exp 1 + runningMaxSq g T) := by
  have hsplit : ∀ t : ℕ,
      max 0 (rho g q t - rho g q (t + 1)) =
        max 0 (rho g q (t + 1) - rho g q t) + (rho g q t - rho g q (t + 1)) := by
    intro t
    rcases le_total (rho g q t) (rho g q (t + 1)) with h | h
    · rw [max_eq_left (sub_nonpos.mpr h), max_eq_right (sub_nonneg.mpr h)]; ring
    · rw [max_eq_right (sub_nonneg.mpr h), max_eq_left (sub_nonpos.mpr h)]; ring
  have hsum_eq :
      ∑ t ∈ range T, max 0 (rho g q t - rho g q (t + 1)) =
        ∑ t ∈ range T, max 0 (rho g q (t + 1) - rho g q t) + (rho g q 0 - rho g q T) := by
    simp_rw [hsplit, Finset.sum_add_distrib]
    congr 1
    induction T with
    | zero => simp
    | succ k ih => rw [Finset.sum_range_succ, ih]; ring
  rw [hsum_eq, rho_zero]
  have htel : ∀ t, max 0 (rho g q (t + 1) - rho g q t) ≤
      q * (Real.log (1 + runningMaxSq g (t + 1)) - Real.log (1 + runningMaxSq g t)) := by
    intro t
    set z_t := Real.log (rho g q t)
    set z_next := Real.log (rho g q (t + 1))
    have hrt : 0 < rho g q t := rho_pos g q t
    have hrn : 0 < rho g q (t + 1) := rho_pos g q (t + 1)
    have hzt_le : z_t ≤ 0 := Real.log_nonpos hrt.le (rho_le_one g hq0 t)
    have hzn_le : z_next ≤ 0 := Real.log_nonpos hrn.le (rho_le_one g hq0 (t + 1))
    have hexp_lip : Real.exp z_next - Real.exp z_t ≤ max 0 (z_next - z_t) := by
      rcases le_total z_t z_next with hzz | hzz
      · have hexp_deriv : Real.exp z_next - Real.exp z_t ≤ z_next - z_t := by
          have h := Real.add_one_le_exp (z_t - z_next)
          have hmul := mul_le_mul_of_nonneg_left h (Real.exp_pos z_next).le
          rw [← Real.exp_add, show z_next + (z_t - z_next) = z_t by ring] at hmul
          have hle1 : Real.exp z_next ≤ 1 := Real.exp_le_one_iff.mpr hzn_le
          nlinarith [sub_nonneg.mpr hzz]
        exact hexp_deriv.trans (le_max_right _ _)
      · have : Real.exp z_next - Real.exp z_t ≤ 0 := sub_nonpos.mpr (Real.exp_le_exp.mpr hzz)
        exact this.trans (le_max_left _ _)
    have hdiff_z : z_next - z_t ≤
        q * (Real.log (1 + runningMaxSq g (t + 1)) - Real.log (1 + runningMaxSq g t)) := by
      have hz_eq : ∀ s, Real.log (rho g q s) =
          q * (Real.log (1 + runningMaxSq g s) - Real.log (1 + runningSumSq g s)) := by
        intro s
        have h1 : 0 < 1 + runningMaxSq g s := by linarith [runningMaxSq_nonneg g s]
        have h2 : 0 < 1 + runningSumSq g s := by linarith [runningSumSq_nonneg g s]
        rw [rho, Real.log_rpow (div_pos h1 h2), Real.log_div h1.ne' h2.ne']
      rw [show z_next = Real.log (rho g q (t + 1)) from rfl,
        show z_t = Real.log (rho g q t) from rfl, hz_eq (t + 1), hz_eq t]
      have hG : Real.log (1 + runningSumSq g t) ≤ Real.log (1 + runningSumSq g (t + 1)) :=
        Real.log_le_log (by linarith [runningSumSq_nonneg g t])
          (by linarith [runningSumSq_mono g (Nat.le_succ t)])
      nlinarith
    have hN_nonneg : 0 ≤ q * (Real.log (1 + runningMaxSq g (t + 1)) -
        Real.log (1 + runningMaxSq g t)) := by
      refine mul_nonneg hq0 (sub_nonneg.mpr (Real.log_le_log ?_ ?_))
      · linarith [runningMaxSq_nonneg g t]
      · linarith [runningMaxSq_mono g (Nat.le_succ t)]
    have hr_eq : rho g q (t + 1) - rho g q t = Real.exp z_next - Real.exp z_t := by
      rw [Real.exp_log hrn, Real.exp_log hrt]
    rw [hr_eq]
    exact max_le hN_nonneg (hexp_lip.trans (max_le hN_nonneg hdiff_z))
  have hsum_le : ∑ t ∈ range T, max 0 (rho g q (t + 1) - rho g q t) ≤
      q * Real.log (1 + runningMaxSq g T) := by
    calc ∑ t ∈ range T, max 0 (rho g q (t + 1) - rho g q t)
        ≤ ∑ t ∈ range T, q * (Real.log (1 + runningMaxSq g (t + 1)) -
            Real.log (1 + runningMaxSq g t)) := Finset.sum_le_sum fun t _ ↦ htel t
      _ = q * (Real.log (1 + runningMaxSq g T) - Real.log (1 + runningMaxSq g 0)) := by
          rw [← Finset.mul_sum, Finset.sum_range_sub (fun t ↦ Real.log (1 + runningMaxSq g t)) T]
      _ = q * Real.log (1 + runningMaxSq g T) := by simp
  have hrhoT : 0 < rho g q T := rho_pos g q T
  have hlogN : 0 ≤ Real.log (1 + runningMaxSq g T) :=
    Real.log_nonneg (by linarith [runningMaxSq_nonneg g T])
  have hqlog : q * Real.log (1 + runningMaxSq g T) ≤ Real.log (1 + runningMaxSq g T) :=
    mul_le_of_le_one_left hlogN hq1
  have h1 : 1 ≤ Real.log (Real.exp 1 + runningMaxSq g T) := by
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos 1) (by
      have := runningMaxSq_nonneg g T
      have := Real.exp_pos 1
      rw [Real.exp_log this]
      linarith)
  have h2 : Real.log (1 + runningMaxSq g T) ≤ Real.log (Real.exp 1 + runningMaxSq g T) :=
    Real.log_le_log (by linarith [runningMaxSq_nonneg g T])
      (by linarith [Real.exp_one_gt_d9])
  linarith

private lemma abs_rpow_sub_one_le_two_abs_log {y q : ℝ} (hy0 : 0 < y) (hy2 : y ≤ 2)
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    |y ^ q - 1| ≤ 2 * |Real.log y| := by
  by_cases hy1 : 1 ≤ y
  · have hlog0 : 0 ≤ Real.log y := Real.log_nonneg hy1
    have hyq1 : 1 ≤ y ^ q := Real.one_le_rpow hy1 hq0
    rw [abs_of_nonneg (sub_nonneg.mpr hyq1), abs_of_nonneg hlog0]
    have hlog2 : Real.log y ≤ 1 := by
      have h1 : Real.log y ≤ Real.log 2 := Real.log_le_log hy0 hy2
      have h2 : Real.log 2 ≤ 1 := by
        rw [← Real.log_exp 1]
        exact Real.log_le_log zero_lt_two (by linarith [Real.exp_one_gt_d9])
      exact h1.trans h2
    have hx0 : 0 ≤ q * Real.log y := mul_nonneg hq0 hlog0
    have hx1 : q * Real.log y ≤ 1 := (mul_le_of_le_one_left hlog0 hq1).trans hlog2
    have hconv := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (1 : ℝ))
      (show 0 ≤ 1 - q * Real.log y by linarith) hx0 (by ring)
    simp only [smul_eq_mul, mul_zero, mul_one, Real.exp_zero, zero_add] at hconv
    have hyq_eq : y ^ q = Real.exp (q * Real.log y) := by
      rw [Real.rpow_def_of_pos hy0, mul_comm]
    rw [hyq_eq]
    have he2 : Real.exp 1 - 1 ≤ 2 := by linarith [Real.exp_one_lt_d9]
    nlinarith [mul_le_of_le_one_left hlog0 hq1]
  · push Not at hy1
    have hlog0 : Real.log y ≤ 0 := Real.log_nonpos hy0.le hy1.le
    have hyq1 : y ^ q ≤ 1 := Real.rpow_le_one hy0.le hy1.le hq0
    rw [abs_of_nonpos (sub_nonpos.mpr hyq1), abs_of_nonpos hlog0]
    have hyq_eq : y ^ q = Real.exp (q * Real.log y) := by
      rw [Real.rpow_def_of_pos hy0, mul_comm]
    rw [hyq_eq]
    have hexp := Real.add_one_le_exp (q * Real.log y)
    nlinarith [mul_le_of_le_one_left (neg_nonneg.mpr hlog0) hq1]

/-- For `q ∈ [0, 1]` and `T : ℕ`,
`∑ t ∈ Icc 0 T, |rho g q (t - 1) / rho g q t - 1| ≤ 4 * Real.log (1 + runningSumSq g T)`. -/
theorem sum_abs_rho_ratio_sub_one_le (g : ℕ → ℝ) {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (T : ℕ) :
    ∑ t ∈ Icc 0 T, |rho g q (t - 1) / rho g q t - 1| ≤ 4 * Real.log (1 + runningSumSq g T) := by
  have hsplit : ∑ t ∈ Icc 0 T, |rho g q (t - 1) / rho g q t - 1| =
      ∑ t ∈ Icc 1 T, |rho g q (t - 1) / rho g q t - 1| := by
    have hIcc : Icc 0 T = insert 0 (Icc 1 T) := by
      ext x; simp only [mem_Icc, mem_insert]; omega
    rw [hIcc, Finset.sum_insert (by simp : (0 : ℕ) ∉ Icc 1 T)]
    simp
  rw [hsplit]
  have hconv : ∑ t ∈ Icc 1 T, |rho g q (t - 1) / rho g q t - 1| =
      ∑ k ∈ range T, |rho g q k / rho g q (k + 1) - 1| := by
    rw [← Finset.Ico_succ_right_eq_Icc, Finset.sum_Ico_eq_sum_range]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp [add_comm]
  rw [hconv]
  have hterm : ∀ k ∈ range T, |rho g q k / rho g q (k + 1) - 1| ≤
      2 * ((Real.log (1 + runningSumSq g (k + 1)) - Real.log (1 + runningSumSq g k)) +
        (Real.log (1 + runningMaxSq g (k + 1)) - Real.log (1 + runningMaxSq g k))) := by
    intro k _
    set y := uRatio g (k + 1) / uRatio g k
    have huk : 0 < uRatio g k := by linarith [one_le_uRatio g k]
    have huk1 : 0 < uRatio g (k + 1) := by linarith [one_le_uRatio g (k + 1)]
    have hy0 : 0 < y := div_pos huk1 huk
    have hy2 : y ≤ 2 := uRatio_succ_div_le_two g k
    have hratio : rho g q k / rho g q (k + 1) = y ^ q := by
      rw [div_eq_mul_inv, ← inv_inv (rho g q k), inv_rho_eq_uRatio_rpow, inv_rho_eq_uRatio_rpow,
        inv_mul_eq_div, ← Real.div_rpow huk1.le huk.le]
    rw [hratio]
    have h1 := abs_rpow_sub_one_le_two_abs_log hy0 hy2 hq0 hq1
    have hlog_y : |Real.log y| ≤
        (Real.log (1 + runningSumSq g (k + 1)) - Real.log (1 + runningSumSq g k)) +
        (Real.log (1 + runningMaxSq g (k + 1)) - Real.log (1 + runningMaxSq g k)) := by
      have hG0 : 0 < 1 + runningSumSq g k := by linarith [runningSumSq_nonneg g k]
      have hG1 : 0 < 1 + runningSumSq g (k + 1) := by linarith [runningSumSq_nonneg g (k + 1)]
      have hN0 : 0 < 1 + runningMaxSq g k := by linarith [runningMaxSq_nonneg g k]
      have hN1 : 0 < 1 + runningMaxSq g (k + 1) := by linarith [runningMaxSq_nonneg g (k + 1)]
      have hly : Real.log y =
          (Real.log (1 + runningSumSq g (k + 1)) - Real.log (1 + runningSumSq g k)) -
          (Real.log (1 + runningMaxSq g (k + 1)) - Real.log (1 + runningMaxSq g k)) := by
        have hy_eq : y = ((1 + runningSumSq g (k + 1)) / (1 + runningMaxSq g (k + 1))) /
            ((1 + runningSumSq g k) / (1 + runningMaxSq g k)) := rfl
        rw [hy_eq, Real.log_div (div_pos hG1 hN1).ne' (div_pos hG0 hN0).ne',
          Real.log_div hG1.ne' hN1.ne', Real.log_div hG0.ne' hN0.ne']
        ring
      have hG_diff : 0 ≤ Real.log (1 + runningSumSq g (k + 1)) -
          Real.log (1 + runningSumSq g k) :=
        sub_nonneg.mpr (Real.log_le_log hG0 (by linarith [runningSumSq_mono g (Nat.le_succ k)]))
      have hN_diff : 0 ≤ Real.log (1 + runningMaxSq g (k + 1)) -
          Real.log (1 + runningMaxSq g k) :=
        sub_nonneg.mpr (Real.log_le_log hN0 (by linarith [runningMaxSq_mono g (Nat.le_succ k)]))
      rw [hly]
      exact (abs_sub _ _).trans (by rw [abs_of_nonneg hG_diff, abs_of_nonneg hN_diff])
    exact h1.trans (mul_le_mul_of_nonneg_left hlog_y zero_le_two)
  calc ∑ k ∈ range T, |rho g q k / rho g q (k + 1) - 1|
      ≤ ∑ k ∈ range T,
          2 * ((Real.log (1 + runningSumSq g (k + 1)) - Real.log (1 + runningSumSq g k)) +
            (Real.log (1 + runningMaxSq g (k + 1)) - Real.log (1 + runningMaxSq g k))) :=
        Finset.sum_le_sum hterm
    _ = 2 * (Real.log (1 + runningSumSq g T) + Real.log (1 + runningMaxSq g T)) := by
        rw [← Finset.mul_sum]
        congr 1
        simp_rw [Finset.sum_add_distrib,
          Finset.sum_range_sub (fun k ↦ Real.log (1 + runningSumSq g k)) T,
          Finset.sum_range_sub (fun k ↦ Real.log (1 + runningMaxSq g k)) T,
          runningSumSq_zero, runningMaxSq_zero, add_zero, Real.log_one, sub_zero]
    _ ≤ 4 * Real.log (1 + runningSumSq g T) := by
        have hle : Real.log (1 + runningMaxSq g T) ≤ Real.log (1 + runningSumSq g T) :=
          Real.log_le_log (by linarith [runningMaxSq_nonneg g T])
            (by linarith [runningMaxSq_le_runningSumSq g T])
        linarith

end Papers.arxiv_2606_08783
