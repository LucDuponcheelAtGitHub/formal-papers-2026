module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ohad Vilk, Baruch Meerson, "Lattice
   Brownian bees with cooperative reproduction: steady states, collapse, and spreading",
   arXiv:2605.29958 (v1), https://arxiv.org/abs/2605.29958. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2605_29958.SteadyStateSpecial

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Certified Rational Bounds for Table 1 Parameters

This module proves certified rational enclosures for the Table 1 steady-state constants of
`arXiv:2605.29958v2` (`ϕₘ` and `ρ` for `k = 2, 4`, `α_c = π² / 2` and `K(1/√2)` for `k = 3`)
under standard Lean axioms, via monotone Riemann step sums after the desingularizing change of
variables `w = 1 - t²` on `[0, 1]`.

## Main declarations

* `Papers.arxiv_2605_29958.phiM2_gt`, `phiM2_lt`, `rho2_gt`, `rho2_lt`: bounds
  `0.22 < ϕₘ(2) < 0.23` and `3.5 < ρ(2) < 3.7`.
* `Papers.arxiv_2605_29958.criticalAlpha_gt`, `criticalAlpha_lt`,
  `legendreK_inv_sqrt_two_gt`, `legendreK_inv_sqrt_two_lt`: bounds `4.93 < α_c < 4.94` and
  `1.84 < K(1/√2) < 1.87`.
* `Papers.arxiv_2605_29958.phiM4_gt`, `phiM4_lt`, `rho4_gt`, `rho4_lt`, `table1_bounds`: bounds
  `5.3 < ϕₘ(4) < 5.55` and `0.15 < ρ(4) < 0.165`, plus the combined Table 1 enclosure.

## Source correspondence

* Table 1 (Sec. 3.1), Sec. 3.3, Sec. 3.4, and Sec. 3.5 (lines 365--366) of `arXiv:2605.29958v2`.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2605_29958

public section

open MeasureTheory Set

private noncomputable def qPoly (k : ℕ) (w : ℝ) : ℝ := ∑ j ∈ Finset.range (k + 1), w ^ j

private lemma qPoly_ge_one {k : ℕ} {w : ℝ} (hw : 0 ≤ w) : 1 ≤ qPoly k w := by
  dsimp [qPoly]; rw [Finset.sum_range_succ']
  linarith [Finset.sum_nonneg (fun j (_ : j ∈ Finset.range k) ↦ pow_nonneg hw (j + 1)),
    pow_zero w]

private lemma integral_subst_one_sub_sq (k : ℕ) (f : ℝ → ℝ) :
    (∫ w in (0 : ℝ)..1, f w * (1 - w ^ (k + 1)) ^ (-(1 / 2 : ℝ))) =
      ∫ t in (0 : ℝ)..1, 2 * f (1 - t ^ 2) / Real.sqrt (qPoly k (1 - t ^ 2)) := by
  let g : ℝ → ℝ := fun w ↦ f w * (1 - w ^ (k + 1)) ^ (-(1 / 2 : ℝ))
  have hderiv : ∀ t ∈ Ioo (0 : ℝ) 1,
      HasDerivWithinAt (fun x : ℝ ↦ 1 - x ^ 2) (-2 * t) (Ioo 0 1) t := fun t _ ↦
    ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_pow 2 t)).hasDerivWithinAt.congr_deriv (by ring)
  have hinj : InjOn (fun x : ℝ ↦ 1 - x ^ 2) (Ioo 0 1) := fun x hx y hy hxy ↦ by
    have := hx.1; have := hy.1; nlinarith
  have himg : (fun x : ℝ ↦ 1 - x ^ 2) '' Ioo 0 1 = Ioo 0 1 := by
    ext w; constructor
    · rintro ⟨t, ht, rfl⟩
      exact ⟨sub_pos.mpr (by nlinarith [ht.1, ht.2]), sub_lt_self 1 (sq_pos_of_pos ht.1)⟩
    · intro hw; refine ⟨Real.sqrt (1 - w), ⟨Real.sqrt_pos.mpr (sub_pos.mpr hw.2), ?_⟩, ?_⟩
      · have hsq : Real.sqrt (1 - w) ^ 2 < 1 := by
          rw [Real.sq_sqrt (sub_pos.mpr hw.2).le]; linarith [hw.1]
        nlinarith [Real.sqrt_nonneg (1 - w)]
      · dsimp only; rw [Real.sq_sqrt (sub_pos.mpr hw.2).le]; ring
  have hsub := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hderiv hinj g
  rw [himg] at hsub
  have hcongr_lhs :
      (∫ t in Ioo (0 : ℝ) 1, |-2 * t| • g (1 - t ^ 2)) =
        ∫ t in Ioo (0 : ℝ) 1, 2 * f (1 - t ^ 2) / Real.sqrt (qPoly k (1 - t ^ 2)) := by
    refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
    rw [smul_eq_mul, abs_mul, abs_neg, abs_of_pos two_pos, abs_of_pos ht.1]; dsimp [g]
    have hq_pos := lt_of_lt_of_le zero_lt_one
      (qPoly_ge_one (k := k) (w := 1 - t ^ 2) (by nlinarith [ht.1, ht.2]))
    have hfac : 1 - (1 - t ^ 2) ^ (k + 1) = t ^ 2 * qPoly k (1 - t ^ 2) := by
      dsimp [qPoly]; linarith [geom_sum_mul (1 - t ^ 2) (k + 1)]
    have hpos_all : 0 < 1 - (1 - t ^ 2) ^ (k + 1) := by
      rw [hfac]; exact mul_pos (sq_pos_of_pos ht.1) hq_pos
    rw [Real.rpow_neg hpos_all.le, ← Real.sqrt_eq_rpow, hfac,
      Real.sqrt_mul (sq_nonneg t), Real.sqrt_sq ht.1.le]
    have hsq_ne : Real.sqrt (qPoly k (1 - t ^ 2)) ≠ 0 := (Real.sqrt_pos.mpr hq_pos).ne'
    field_simp [ht.1.ne', hsq_ne]
  rw [hcongr_lhs, setIntegral_congr_set Ioo_ae_eq_Ioc] at hsub
  rw [setIntegral_congr_set Ioo_ae_eq_Ioc] at hsub
  rw [← intervalIntegral.integral_of_le zero_le_one,
    ← intervalIntegral.integral_of_le zero_le_one] at hsub
  exact hsub

private lemma continuous_qPoly (k : ℕ) : Continuous (fun w : ℝ ↦ qPoly k w) := by
  induction k with
  | zero =>
      have h0 : (fun w : ℝ ↦ qPoly 0 w) = fun _ ↦ 1 := by ext w; simp [qPoly]
      rw [h0]; exact continuous_const
  | succ n ih =>
      have h1 : (fun w : ℝ ↦ qPoly (n + 1) w) = fun w ↦ qPoly n w + w ^ (n + 1) := by
        ext w; simp only [qPoly, Finset.sum_range_succ]
      rw [h1]; exact ih.add (continuous_pow (n + 1))

private lemma continuousOn_subst_i1 (k : ℕ) :
    ContinuousOn (fun t : ℝ ↦ 2 / Real.sqrt (qPoly k (1 - t ^ 2))) (Icc 0 1) :=
  continuousOn_const.div
    ((continuous_qPoly k).comp (continuous_const.sub (continuous_pow 2))).sqrt.continuousOn
    fun t ht ↦ (Real.sqrt_pos.mpr (lt_of_lt_of_le zero_lt_one
      (qPoly_ge_one (by nlinarith [ht.1, ht.2])))).ne'

private lemma continuousOn_subst_i2 (k : ℕ) :
    ContinuousOn (fun t : ℝ ↦ 2 * (1 - t ^ 2) / Real.sqrt (qPoly k (1 - t ^ 2))) (Icc 0 1) :=
  (continuousOn_const.mul (continuousOn_const.sub (continuousOn_id.pow 2))).div
    ((continuous_qPoly k).comp (continuous_const.sub (continuous_pow 2))).sqrt.continuousOn
    fun t ht ↦ (Real.sqrt_pos.mpr (lt_of_lt_of_le zero_lt_one
      (qPoly_ge_one (by nlinarith [ht.1, ht.2])))).ne'

private lemma monotoneOn_subst_i1 (k : ℕ) :
    MonotoneOn (fun t : ℝ ↦ 2 / Real.sqrt (qPoly k (1 - t ^ 2))) (Icc 0 1) :=
  fun t₁ ht₁ t₂ ht₂ _ ↦ by
    have hw₂ : 0 ≤ 1 - t₂ ^ 2 := by nlinarith [ht₂.1, ht₂.2]
    have hq_le : qPoly k (1 - t₂ ^ 2) ≤ qPoly k (1 - t₁ ^ 2) := by
      dsimp [qPoly]
      exact Finset.sum_le_sum fun j _ ↦ pow_le_pow_left₀ hw₂ (by nlinarith [ht₁.1, ht₂.1]) j
    exact div_le_div_of_nonneg_left (by norm_num)
      (Real.sqrt_pos.mpr (lt_of_lt_of_le zero_lt_one (qPoly_ge_one (k := k) hw₂)))
      (Real.sqrt_le_sqrt hq_le)

private lemma antitoneOn_subst_i2_two :
    AntitoneOn (fun t : ℝ ↦ 2 * (1 - t ^ 2) / Real.sqrt (qPoly 2 (1 - t ^ 2)))
      (Icc 0 1) := fun t₁ ht₁ t₂ ht₂ _ ↦ by
  set w₁ := 1 - t₁ ^ 2; set w₂ := 1 - t₂ ^ 2
  have hw₁ : 0 ≤ w₁ := by dsimp [w₁]; nlinarith [ht₁.1, ht₁.2]
  have hw₂ : 0 ≤ w₂ := by dsimp [w₂]; nlinarith [ht₂.1, ht₂.2]
  have hw_le : w₂ ≤ w₁ := by dsimp [w₁, w₂]; nlinarith [ht₁.1, ht₂.1]
  have hq₁ := lt_of_lt_of_le zero_lt_one (qPoly_ge_one (k := 2) hw₁)
  have hq₂ := lt_of_lt_of_le zero_lt_one (qPoly_ge_one (k := 2) hw₂)
  have hsq_le :
      (2 * w₂ / Real.sqrt (qPoly 2 w₂)) ^ 2 ≤ (2 * w₁ / Real.sqrt (qPoly 2 w₁)) ^ 2 := by
    rw [div_pow, div_pow, Real.sq_sqrt hq₂.le, Real.sq_sqrt hq₁.le, div_le_div_iff₀ hq₂ hq₁]
    simp only [qPoly, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      pow_zero]
    have : 0 ≤ 4 * (w₁ - w₂) * (w₁ + w₂ + w₁ * w₂) :=
      mul_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr hw_le)) (by positivity)
    linarith
  have hnn2 : 0 ≤ 2 * w₂ / Real.sqrt (qPoly 2 w₂) := by positivity
  have hnn1 : 0 ≤ 2 * w₁ / Real.sqrt (qPoly 2 w₁) := by positivity
  nlinarith

private lemma antitoneOn_subst_i2_four :
    AntitoneOn (fun t : ℝ ↦ 2 * (1 - t ^ 2) / Real.sqrt (qPoly 4 (1 - t ^ 2)))
      (Icc 0 1) := fun t₁ ht₁ t₂ ht₂ _ ↦ by
  set w₁ := 1 - t₁ ^ 2; set w₂ := 1 - t₂ ^ 2
  have hw₁ : 0 ≤ w₁ := by dsimp [w₁]; nlinarith [ht₁.1, ht₁.2]
  have hw₂ : 0 ≤ w₂ := by dsimp [w₂]; nlinarith [ht₂.1, ht₂.2]
  have hw₁_le : w₁ ≤ 1 := by dsimp [w₁]; nlinarith [ht₁.1]
  have hw₂_le : w₂ ≤ 1 := by dsimp [w₂]; nlinarith [ht₂.1]
  have hw_le : w₂ ≤ w₁ := by dsimp [w₁, w₂]; nlinarith [ht₁.1, ht₂.1]
  have hq₁ := lt_of_lt_of_le zero_lt_one (qPoly_ge_one (k := 4) hw₁)
  have hq₂ := lt_of_lt_of_le zero_lt_one (qPoly_ge_one (k := 4) hw₂)
  have hsq_le :
      (2 * w₂ / Real.sqrt (qPoly 4 w₂)) ^ 2 ≤ (2 * w₁ / Real.sqrt (qPoly 4 w₁)) ^ 2 := by
    rw [div_pow, div_pow, Real.sq_sqrt hq₂.le, Real.sq_sqrt hq₁.le, div_le_div_iff₀ hq₂ hq₁]
    simp only [qPoly, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      pow_zero]
    have hwm : w₁ * w₂ ≤ 1 := by nlinarith
    have hwm2 : w₁ ^ 2 * w₂ ^ 2 ≤ 1 := by
      calc w₁ ^ 2 * w₂ ^ 2 = (w₁ * w₂) ^ 2 := by ring
        _ ≤ 1 ^ 2 := pow_le_pow_left₀ (mul_nonneg hw₁ hw₂) hwm 2
        _ = 1 := one_pow 2
    have : 0 ≤ 4 * (w₁ - w₂) *
        ((w₁ + w₂) * (1 - w₁ ^ 2 * w₂ ^ 2) + w₁ * w₂ * (1 - w₁ * w₂)) :=
      mul_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr hw_le))
        (add_nonneg (mul_nonneg (add_nonneg hw₁ hw₂) (sub_nonneg.mpr hwm2))
          (mul_nonneg (mul_nonneg hw₁ hw₂) (sub_nonneg.mpr hwm)))
    linarith
  have hnn2 : 0 ≤ 2 * w₂ / Real.sqrt (qPoly 4 w₂) := by positivity
  have hnn1 : 0 ≤ 2 * w₁ / Real.sqrt (qPoly 4 w₁) := by positivity
  nlinarith

private lemma riemann_bounds_of_monotoneOn {g : ℝ → ℝ} (hg_cont : ContinuousOn g (Icc 0 1))
    (hg_mono : MonotoneOn g (Icc 0 1)) {N : ℕ} (hN : 0 < N) {lo hi : ℕ → ℝ}
    (hbd : ∀ i < N, lo i ≤ g ((i : ℝ) / N) ∧ g (((i + 1 : ℕ) : ℝ) / N) ≤ hi i) :
    (∑ i ∈ Finset.range N, lo i) / N ≤ ∫ t in (0 : ℝ)..1, g t ∧
      ∫ t in (0 : ℝ)..1, g t ≤ (∑ i ∈ Finset.range N, hi i) / N := by
  have hg_int : IntervalIntegrable g volume 0 1 := hg_cont.intervalIntegrable_of_Icc zero_le_one
  let a : ℕ → ℝ := fun i ↦ (i : ℝ) / N; have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hint : ∀ i < N, IntervalIntegrable g volume (a i) (a (i + 1)) := fun i hi_lt ↦
    hg_int.mono_set (by
      rw [uIcc_of_le (div_le_div_of_nonneg_right (by norm_cast; omega) hN_pos.le),
        uIcc_of_le zero_le_one]
      exact Icc_subset_Icc (div_nonneg (Nat.cast_nonneg _) hN_pos.le)
        ((div_le_one hN_pos).mpr (by norm_cast)))
  have hadj := intervalIntegral.sum_integral_adjacent_intervals hint
  rw [show a 0 = 0 by simp [a], show a N = 1 by simp [a, div_self hN_pos.ne']] at hadj
  have hstep : ∀ i ∈ Finset.range N,
      lo i / N ≤ (∫ t in a i..a (i + 1), g t) ∧ (∫ t in a i..a (i + 1), g t) ≤ hi i / N := by
    intro i hi_mem; have hi_lt := Finset.mem_range.mp hi_mem
    have hai_le : a i ≤ a (i + 1) := div_le_div_of_nonneg_right (by norm_cast; omega) hN_pos.le
    have hai_sub : Icc (a i) (a (i + 1)) ⊆ Icc 0 1 :=
      Icc_subset_Icc (div_nonneg (Nat.cast_nonneg _) hN_pos.le)
        ((div_le_one hN_pos).mpr (by norm_cast))
    obtain ⟨hlo, hhi⟩ := hbd i hi_lt
    have hlow := intervalIntegral.integral_mono_on hai_le intervalIntegrable_const (hint i hi_lt)
      fun t ht ↦ hlo.trans (hg_mono (hai_sub (left_mem_Icc.mpr hai_le)) (hai_sub ht) ht.1)
    have hupp := intervalIntegral.integral_mono_on hai_le (hint i hi_lt) intervalIntegrable_const
      fun t ht ↦ (hg_mono (hai_sub ht) (hai_sub (right_mem_Icc.mpr hai_le)) ht.2).trans hhi
    have hlen : a (i + 1) - a i = 1 / (N : ℝ) := by dsimp [a]; push_cast; field_simp; ring
    rw [intervalIntegral.integral_const, smul_eq_mul, hlen] at hlow hupp
    exact ⟨by simpa [div_eq_mul_inv, mul_comm] using hlow,
      by simpa [div_eq_mul_inv, mul_comm] using hupp⟩
  rw [← hadj, Finset.sum_div, Finset.sum_div]
  exact ⟨Finset.sum_le_sum fun i hm ↦ (hstep i hm).1,
    Finset.sum_le_sum fun i hm ↦ (hstep i hm).2⟩

private def qNumAux (k N i : ℕ) : ℕ → ℕ
  | 0 => 0
  | j + 1 => qNumAux k N i j + (N ^ 2 - i ^ 2) ^ j * N ^ (2 * (k - j))

private lemma qPoly_mul_eq_qNumAux {k N i : ℕ} (hi : i ≤ N) (hN : 0 < N) :
    qPoly k (1 - ((i : ℝ) / N) ^ 2) * (N : ℝ) ^ (2 * k) = (qNumAux k N i (k + 1) : ℝ) := by
  have hcast : ∀ m ≤ k + 1, ((qNumAux k N i m : ℕ) : ℝ) =
      ∑ j ∈ Finset.range m, ((N : ℝ) ^ 2 - (i : ℝ) ^ 2) ^ j * (N : ℝ) ^ (2 * (k - j)) := by
    intro m hm; induction m with
    | zero => simp [qNumAux]
    | succ j ih =>
      rw [qNumAux, Nat.cast_add, ih (Nat.le_of_succ_le hm), Finset.sum_range_succ]
      congr 1; rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_pow,
        Nat.cast_sub (Nat.pow_le_pow_left hi 2), Nat.cast_pow, Nat.cast_pow]
  rw [hcast (k + 1) le_rfl]; dsimp [qPoly]; rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun j hj ↦ ?_; rw [Finset.mem_range] at hj
  have hN_ne : (N : ℝ) ≠ 0 := (Nat.cast_pos.mpr hN).ne'
  have hsplit : 2 * k = 2 * j + 2 * (k - j) := by omega
  rw [show 1 - ((i : ℝ) / N) ^ 2 = ((N : ℝ) ^ 2 - (i : ℝ) ^ 2) / (N : ℝ) ^ 2 by field_simp,
    div_pow, ← pow_mul, mul_comm 2 j, hsplit, pow_add, pow_mul (N : ℝ) 2 j, ← pow_mul]
  field_simp; ring

private def sumSlice (L : List ℕ) (a : ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => sumSlice L a n + L.getD (a + n) 0

private lemma sumSlice_eq (L : List ℕ) (a n : ℕ) :
    (sumSlice L a n : ℝ) = ∑ i ∈ Finset.range n, (L.getD (a + i) 0 : ℝ) := by
  induction n with
  | zero => simp [sumSlice]
  | succ m ih => rw [sumSlice, Nat.cast_add, ih, Finset.sum_range_succ]

private lemma sum_get_div (L : List ℕ) (a : ℕ) :
    (∑ i ∈ Finset.range 90, (L.getD (a + i) 0 : ℝ) / 1000) / (90 : ℕ) =
      (sumSlice L a 90 : ℝ) / 90000 := by
  rw [← Finset.sum_div, sumSlice_eq]; ring

private lemma sum_get_succ_div (L : List ℕ) (a : ℕ) :
    (∑ i ∈ Finset.range 90, ((L.getD (a + i) 0 + 1 : ℕ) : ℝ) / 1000) / (90 : ℕ) =
      ((sumSlice L a 90 + 90 : ℕ) : ℝ) / 90000 := by
  rw [← Finset.sum_div,
    show ∑ i ∈ Finset.range 90, ((L.getD (a + i) 0 + 1 : ℕ) : ℝ) =
        ∑ i ∈ Finset.range 90, ((L.getD (a + i) 0 : ℝ) + 1) from
      Finset.sum_congr rfl fun i _ ↦ by push_cast; rfl,
    Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one,
    ← sumSlice_eq]
  push_cast; ring

private lemma subst_point_bounds {k p i : ℕ} (hi : i ≤ 90) (v : ℕ)
    (hlo : v ^ 2 * (qNumAux k 90 i (k + 1) * 90 ^ (4 * p)) ≤
      4 * 1000 ^ 2 * (90 ^ 2 - i ^ 2) ^ (2 * p) * 90 ^ (2 * k))
    (hhi : 4 * 1000 ^ 2 * (90 ^ 2 - i ^ 2) ^ (2 * p) * 90 ^ (2 * k) ≤
      (v + 1) ^ 2 * (qNumAux k 90 i (k + 1) * 90 ^ (4 * p))) :
    (v : ℝ) / 1000 ≤
        2 * (1 - ((i : ℝ) / 90) ^ 2) ^ p / Real.sqrt (qPoly k (1 - ((i : ℝ) / 90) ^ 2)) ∧
      2 * (1 - ((i : ℝ) / 90) ^ 2) ^ p / Real.sqrt (qPoly k (1 - ((i : ℝ) / 90) ^ 2)) ≤
        ((v + 1 : ℕ) : ℝ) / 1000 := by
  have hcast : (((90 ^ 2 - i ^ 2 : ℕ) : ℝ)) = (90 : ℝ) ^ 2 - (i : ℝ) ^ 2 := by
    rw [Nat.cast_sub (Nat.pow_le_pow_left hi 2)]; norm_cast
  have hloR : (v : ℝ) ^ 2 * ((qNumAux k 90 i (k + 1) : ℝ) * (90 : ℝ) ^ (4 * p)) ≤
      4 * 1000 ^ 2 * ((90 : ℝ) ^ 2 - (i : ℝ) ^ 2) ^ (2 * p) * (90 : ℝ) ^ (2 * k) := by
    rw [← hcast]; exact_mod_cast hlo
  have hhiR : 4 * 1000 ^ 2 * ((90 : ℝ) ^ 2 - (i : ℝ) ^ 2) ^ (2 * p) * (90 : ℝ) ^ (2 * k) ≤
      ((v + 1 : ℕ) : ℝ) ^ 2 * ((qNumAux k 90 i (k + 1) : ℝ) * (90 : ℝ) ^ (4 * p)) := by
    rw [← hcast]; exact_mod_cast hhi
  rw [← qPoly_mul_eq_qNumAux hi (by norm_num)] at hloR hhiR
  have hw0 : 0 ≤ 1 - ((i : ℝ) / 90) ^ 2 := by
    have hiR : (i : ℝ) ≤ 90 := by exact_mod_cast hi
    have hdiv : (i : ℝ) / 90 ≤ 1 := (div_le_one (by norm_num)).mpr hiR
    nlinarith [div_nonneg (Nat.cast_nonneg i) (by norm_num : (0 : ℝ) ≤ 90)]
  have hq_pos := lt_of_lt_of_le zero_lt_one (qPoly_ge_one (k := k) hw0)
  have hw_pow : ((90 : ℝ) ^ 2 - (i : ℝ) ^ 2) ^ (2 * p) =
      (1 - ((i : ℝ) / 90) ^ 2) ^ (2 * p) * (90 : ℝ) ^ (4 * p) := by
    rw [show (90 : ℝ) ^ 2 - (i : ℝ) ^ 2 = (1 - ((i : ℝ) / 90) ^ 2) * (90 : ℝ) ^ 2 by field_simp,
      mul_pow, ← pow_mul, mul_comm 2 (2 * p), show 2 * p * 2 = 4 * p by ring]
  rw [hw_pow] at hloR hhiR
  have h90_pos : (0 : ℝ) < (90 : ℝ) ^ (4 * p) * (90 : ℝ) ^ (2 * k) := by positivity
  have hval_sq :
      (2 * (1 - ((i : ℝ) / 90) ^ 2) ^ p / Real.sqrt (qPoly k (1 - ((i : ℝ) / 90) ^ 2))) ^ 2 =
        4 * (1 - ((i : ℝ) / 90) ^ 2) ^ (2 * p) / qPoly k (1 - ((i : ℝ) / 90) ^ 2) := by
    rw [div_pow, mul_pow, ← pow_mul, mul_comm p 2, Real.sq_sqrt hq_pos.le]; norm_num
  have hs1 : ((v : ℝ) / 1000) ^ 2 ≤
      (2 * (1 - ((i : ℝ) / 90) ^ 2) ^ p / Real.sqrt (qPoly k (1 - ((i : ℝ) / 90) ^ 2))) ^ 2 := by
    rw [hval_sq, div_pow (v : ℝ) 1000, div_le_div_iff₀ (by norm_num) hq_pos]
    nlinarith [show (v : ℝ) ^ 2 * qPoly k (1 - ((i : ℝ) / 90) ^ 2) *
        ((90 : ℝ) ^ (4 * p) * (90 : ℝ) ^ (2 * k)) ≤
        4 * 1000 ^ 2 * (1 - ((i : ℝ) / 90) ^ 2) ^ (2 * p) *
        ((90 : ℝ) ^ (4 * p) * (90 : ℝ) ^ (2 * k)) by nlinarith]
  have hs2 : (2 * (1 - ((i : ℝ) / 90) ^ 2) ^ p /
        Real.sqrt (qPoly k (1 - ((i : ℝ) / 90) ^ 2))) ^ 2 ≤
      (((v + 1 : ℕ) : ℝ) / 1000) ^ 2 := by
    rw [hval_sq, div_pow ((v + 1 : ℕ) : ℝ) 1000, div_le_div_iff₀ hq_pos (by norm_num)]
    nlinarith [show 4 * 1000 ^ 2 * (1 - ((i : ℝ) / 90) ^ 2) ^ (2 * p) *
        ((90 : ℝ) ^ (4 * p) * (90 : ℝ) ^ (2 * k)) ≤
        ((v + 1 : ℕ) : ℝ) ^ 2 * qPoly k (1 - ((i : ℝ) / 90) ^ 2) *
        ((90 : ℝ) ^ (4 * p) * (90 : ℝ) ^ (2 * k)) by nlinarith]
  have hnn1 : 0 ≤ (v : ℝ) / 1000 := by positivity
  have hnn2 : 0 ≤ 2 * (1 - ((i : ℝ) / 90) ^ 2) ^ p /
      Real.sqrt (qPoly k (1 - ((i : ℝ) / 90) ^ 2)) := by positivity
  have hnn3 : 0 ≤ ((v + 1 : ℕ) : ℝ) / 1000 := by positivity
  exact ⟨by nlinarith, by nlinarith⟩

private lemma integralI1_bounds_of_table {k : ℕ} (L : List ℕ)
    (hchk : (List.range 91).all (fun i ↦
      let v := L.getD i 0; let lhs := qNumAux k 90 i (k + 1)
      let rhs := 4 * 1000 ^ 2 * 90 ^ (2 * k)
      Nat.ble (v ^ 2 * lhs) rhs && Nat.ble rhs ((v + 1) ^ 2 * lhs)) = true) :
    (sumSlice L 0 90 : ℝ) / 90000 ≤ integralI1 k ∧
      integralI1 k ≤ ((sumSlice L 1 90 + 90 : ℕ) : ℝ) / 90000 := by
  have hall : ∀ i ≤ 90,
      ((L.getD i 0 : ℝ) / 1000) ≤ 2 / Real.sqrt (qPoly k (1 - ((i : ℝ) / 90) ^ 2)) ∧
        2 / Real.sqrt (qPoly k (1 - ((i : ℝ) / 90) ^ 2)) ≤
          (((L.getD i 0 + 1 : ℕ) : ℝ) / 1000) := fun i hi ↦ by
    have hp := List.all_eq_true.mp hchk i (List.mem_range.mpr (by omega))
    simp only [Bool.and_eq_true, Nat.ble_eq] at hp
    simpa only [pow_zero, mul_one] using
      subst_point_bounds (p := 0) hi (L.getD i 0) (by simpa using hp.1) (by simpa using hp.2)
  have hrb := riemann_bounds_of_monotoneOn (continuousOn_subst_i1 k) (monotoneOn_subst_i1 k)
    (N := 90) (by norm_num) (lo := fun i ↦ (L.getD (0 + i) 0 : ℝ) / 1000)
    (hi := fun i ↦ (((L.getD (1 + i) 0 + 1 : ℕ) : ℝ) / 1000))
    (fun i hi ↦ ⟨by simpa using (hall i (by omega)).1,
      by rw [add_comm 1 i]; exact (hall (i + 1) (by omega)).2⟩)
  have heq : integralI1 k = ∫ t in (0 : ℝ)..1, 2 / Real.sqrt (qPoly k (1 - t ^ 2)) := by
    rw [integralI1_def]
    simpa only [one_mul, mul_one] using integral_subst_one_sub_sq k (fun _ ↦ 1)
  rw [← heq, sum_get_div, sum_get_succ_div] at hrb; exact hrb

private lemma integralI2_bounds_of_table {k : ℕ}
    (hanti : AntitoneOn (fun t : ℝ ↦ 2 * (1 - t ^ 2) / Real.sqrt (qPoly k (1 - t ^ 2))) (Icc 0 1))
    (L : List ℕ) (hchk : (List.range 91).all (fun i ↦
      let v := L.getD i 0; let lhs := qNumAux k 90 i (k + 1) * 90 ^ 4
      let rhs := 4 * 1000 ^ 2 * (90 ^ 2 - i ^ 2) ^ 2 * 90 ^ (2 * k)
      Nat.ble (v ^ 2 * lhs) rhs && Nat.ble rhs ((v + 1) ^ 2 * lhs)) = true) :
    (sumSlice L 1 90 : ℝ) / 90000 ≤ integralI2 k ∧
      integralI2 k ≤ ((sumSlice L 0 90 + 90 : ℕ) : ℝ) / 90000 := by
  have hall : ∀ i ≤ 90,
      ((L.getD i 0 : ℝ) / 1000) ≤
          2 * (1 - ((i : ℝ) / 90) ^ 2) / Real.sqrt (qPoly k (1 - ((i : ℝ) / 90) ^ 2)) ∧
        2 * (1 - ((i : ℝ) / 90) ^ 2) / Real.sqrt (qPoly k (1 - ((i : ℝ) / 90) ^ 2)) ≤
          (((L.getD i 0 + 1 : ℕ) : ℝ) / 1000) := fun i hi ↦ by
    have hp := List.all_eq_true.mp hchk i (List.mem_range.mpr (by omega))
    simp only [Bool.and_eq_true, Nat.ble_eq] at hp
    simpa only [pow_one] using
      subst_point_bounds (p := 1) hi (L.getD i 0) (by simpa using hp.1) (by simpa using hp.2)
  have hneg := riemann_bounds_of_monotoneOn (continuousOn_subst_i2 k).neg hanti.neg
    (N := 90) (by norm_num) (lo := fun i ↦ -(((L.getD (0 + i) 0 + 1 : ℕ) : ℝ) / 1000))
    (hi := fun i ↦ -((L.getD (1 + i) 0 : ℝ) / 1000))
    (fun i hi ↦ ⟨neg_le_neg (by simpa using (hall i (by omega)).2),
      neg_le_neg (by rw [add_comm 1 i]; exact (hall (i + 1) (by omega)).1)⟩)
  have hint_neg :
      (∫ t in (0 : ℝ)..1, (-fun t ↦ 2 * (1 - t ^ 2) / Real.sqrt (qPoly k (1 - t ^ 2))) t) =
        -(∫ t in (0 : ℝ)..1, 2 * (1 - t ^ 2) / Real.sqrt (qPoly k (1 - t ^ 2))) :=
    intervalIntegral.integral_neg
  simp only [Finset.sum_neg_distrib, neg_div] at hneg
  rw [hint_neg, sum_get_succ_div, sum_get_div,
    ← integral_subst_one_sub_sq k (fun w ↦ w), ← integralI2_def] at hneg
  exact ⟨by linarith [hneg.2], by linarith [hneg.1]⟩

private def tblI1_2 : List ℕ :=
  [1154,1154,1154,1155,1155,1156,1157,1158,1159,1160,1161,1163,1165,1166,1168,1170,1173,1175,
   1178,1180,1183,1186,1190,1193,1196,1200,1204,1208,1212,1217,1221,1226,1231,1236,1242,1247,
   1253,1259,1265,1272,1278,1285,1292,1299,1307,1315,1323,1331,1340,1348,1357,1367,1376,1386,
   1396,1407,1418,1429,1440,1452,1464,1477,1490,1503,1516,1530,1544,1559,1574,1590,1605,1622,
   1638,1655,1673,1690,1709,1727,1746,1766,1786,1806,1826,1847,1868,1890,1911,1933,1955,1977,
   2000]

private def tblI2_2 : List ℕ :=
  [1154,1154,1154,1154,1153,1152,1152,1151,1150,1148,1147,1146,1144,1142,1140,1138,1136,1133,
   1131,1128,1125,1122,1118,1115,1111,1108,1104,1099,1095,1090,1086,1081,1075,1070,1064,1059,
   1052,1046,1040,1033,1026,1018,1011,1003,994,986,977,968,958,949,938,928,917,905,894,881,
   869,856,842,828,813,798,782,766,749,732,714,695,675,655,634,612,589,566,542,516,490,463,
   434,405,374,343,310,276,240,204,166,126,85,43,0]

private def tblI1_3 : List ℕ :=
  [1000,1000,1000,1000,1001,1002,1003,1004,1005,1007,1009,1011,1013,1015,1018,1021,1024,1027,
   1030,1034,1037,1041,1046,1050,1055,1059,1065,1070,1075,1081,1087,1093,1100,1107,1114,1121,
   1128,1136,1144,1153,1161,1170,1180,1189,1199,1209,1219,1230,1241,1253,1264,1277,1289,1302,
   1315,1328,1342,1356,1371,1386,1401,1417,1433,1449,1466,1483,1501,1519,1537,1555,1574,1594,
   1613,1633,1653,1673,1694,1715,1736,1757,1779,1801,1822,1844,1866,1889,1911,1933,1955,1977,
   2000]

private def tblI1_4 : List ℕ :=
  [894,894,894,895,896,897,898,899,901,903,905,907,910,913,916,919,923,926,930,935,939,944,949,
   954,960,966,972,978,985,992,999,1006,1014,1022,1031,1039,1048,1058,1067,1077,1088,1098,1109,
   1121,1132,1145,1157,1170,1183,1196,1210,1225,1239,1254,1270,1285,1301,1318,1335,1352,1370,
   1387,1406,1424,1443,1462,1482,1502,1522,1542,1563,1583,1604,1626,1647,1668,1690,1712,1734,
   1756,1778,1800,1822,1844,1866,1888,1911,1933,1955,1977,2000]

private def tblI2_4 : List ℕ :=
  [894,894,894,894,894,894,894,894,894,894,894,894,894,894,894,894,893,893,893,893,893,893,892,
   892,891,891,891,890,889,889,888,887,886,885,883,882,881,879,877,875,873,870,868,865,862,858,
   855,851,846,842,837,831,825,819,812,805,797,789,780,771,761,750,738,726,713,699,685,669,653,
   635,617,598,577,556,533,509,485,458,431,403,373,342,309,275,240,204,166,126,85,43,0]

private lemma integralI1_two_bounds :
    (125725 / 90000 : ℝ) ≤ integralI1 2 ∧ integralI1 2 ≤ (126661 / 90000 : ℝ) := by
  have h := integralI1_bounds_of_table (k := 2) tblI1_2 (by decide)
  rw [show sumSlice tblI1_2 0 90 = 125725 by decide,
    show sumSlice tblI1_2 1 90 + 90 = 126661 by decide] at h
  norm_num at h ⊢; exact h

private lemma integralI2_two_bounds :
    (76991 / 90000 : ℝ) ≤ integralI2 2 ∧ integralI2 2 ≤ (78235 / 90000 : ℝ) := by
  have h := integralI2_bounds_of_table antitoneOn_subst_i2_two tblI2_2 (by decide)
  rw [show sumSlice tblI2_2 1 90 = 76991 by decide,
    show sumSlice tblI2_2 0 90 + 90 = 78235 by decide] at h
  norm_num at h ⊢; exact h

private lemma integralI1_three_bounds :
    (117447 / 90000 : ℝ) ≤ integralI1 3 ∧ integralI1 3 ≤ (118537 / 90000 : ℝ) := by
  have h := integralI1_bounds_of_table (k := 3) tblI1_3 (by decide)
  rw [show sumSlice tblI1_3 0 90 = 117447 by decide,
    show sumSlice tblI1_3 1 90 + 90 = 118537 by decide] at h
  norm_num at h ⊢; exact h

private lemma integralI1_four_bounds :
    (112240 / 90000 : ℝ) ≤ integralI1 4 ∧ integralI1 4 ≤ (113436 / 90000 : ℝ) := by
  have h := integralI1_bounds_of_table (k := 4) tblI1_4 (by decide)
  rw [show sumSlice tblI1_4 0 90 = 112240 by decide,
    show sumSlice tblI1_4 1 90 + 90 = 113436 by decide] at h
  norm_num at h ⊢; exact h

private lemma integralI2_four_bounds :
    (65731 / 90000 : ℝ) ≤ integralI2 4 ∧ integralI2 4 ≤ (66715 / 90000 : ℝ) := by
  have h := integralI2_bounds_of_table antitoneOn_subst_i2_four tblI2_4 (by decide)
  rw [show sumSlice tblI2_4 1 90 = 65731 by decide,
    show sumSlice tblI2_4 0 90 + 90 = 66715 by decide] at h
  norm_num at h ⊢; exact h

/-- Lower bound `0.22 < ϕₘ(2)` for the Table 1 rescaled `k = 2` peak density. -/
theorem phiM2_gt : (0.22 : ℝ) < phiM2 := by
  rw [phiM2_def]; obtain ⟨_, hi⟩ := integralI2_two_bounds
  have := integralI2_pos 2; rw [lt_div_iff₀ (by positivity)]; nlinarith

/-- Upper bound `ϕₘ(2) < 0.23` for the Table 1 rescaled `k = 2` peak density. -/
theorem phiM2_lt : phiM2 < (0.23 : ℝ) := by
  rw [phiM2_def]; obtain ⟨hlo, _⟩ := integralI2_two_bounds
  have := integralI2_pos 2; rw [div_lt_iff₀ (by positivity)]; nlinarith

/-- Lower bound `3.5 < ρ(2)` for the Table 1 rescaled `k = 2` half-width. -/
theorem rho2_gt : (3.5 : ℝ) < rho2 := by
  rw [rho2_def]; obtain ⟨hlo1, _⟩ := integralI1_two_bounds
  obtain ⟨hlo2, _⟩ := integralI2_two_bounds; nlinarith

/-- Upper bound `ρ(2) < 3.7` for the Table 1 rescaled `k = 2` half-width. -/
theorem rho2_lt : rho2 < (3.7 : ℝ) := by
  rw [rho2_def]; obtain ⟨_, hhi1⟩ := integralI1_two_bounds
  obtain ⟨_, hhi2⟩ := integralI2_two_bounds
  have := integralI1_pos 2; have := integralI2_pos 2; nlinarith

/-- Lower bound `4.93 < α_c` for the Table 1 critical `k = 3` rate-to-diffusion ratio. -/
theorem criticalAlpha_gt : (4.93 : ℝ) < criticalAlpha := by
  rw [criticalAlpha_def]; nlinarith [Real.pi_gt_d4]

/-- Upper bound `α_c < 4.94` for the Table 1 critical `k = 3` rate-to-diffusion ratio. -/
theorem criticalAlpha_lt : criticalAlpha < (4.94 : ℝ) := by
  rw [criticalAlpha_def]; nlinarith [Real.pi_lt_d4, Real.pi_pos]

/-- Lower bound `1.84 < K(1 / √2)` for the Table 1 complete elliptic integral. -/
theorem legendreK_inv_sqrt_two_gt :
    (1.84 : ℝ) < TauCeti.Real.legendreK (1 / Real.sqrt 2) := by
  rw [show TauCeti.Real.legendreK (1 / Real.sqrt 2) = Real.sqrt 2 * integralI1 3 by
    rw [integralI1_three_eq_legendreK]
    field_simp [(Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne']]
  have hs2 : (1.414 : ℝ) < Real.sqrt 2 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  obtain ⟨hlo, _⟩ := integralI1_three_bounds; nlinarith

/-- Upper bound `K(1 / √2) < 1.87` for the Table 1 complete elliptic integral. -/
theorem legendreK_inv_sqrt_two_lt :
    TauCeti.Real.legendreK (1 / Real.sqrt 2) < (1.87 : ℝ) := by
  rw [show TauCeti.Real.legendreK (1 / Real.sqrt 2) = Real.sqrt 2 * integralI1 3 by
    rw [integralI1_three_eq_legendreK]
    field_simp [(Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne']]
  have hs2 : Real.sqrt 2 < (1.415 : ℝ) := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  obtain ⟨_, hhi⟩ := integralI1_three_bounds; have := integralI1_pos 3; nlinarith

/-- Lower bound `5.3 < ϕₘ(4)` for the Table 1 rescaled `k = 4` peak density. -/
theorem phiM4_gt : (5.3 : ℝ) < phiM4 := by
  rw [phiM4_def]; obtain ⟨hlo, _⟩ := integralI2_four_bounds; nlinarith

/-- Upper bound `ϕₘ(4) < 5.55` for the Table 1 rescaled `k = 4` peak density. -/
theorem phiM4_lt : phiM4 < (5.55 : ℝ) := by
  rw [phiM4_def]; obtain ⟨_, hhi⟩ := integralI2_four_bounds; have := integralI2_pos 4; nlinarith

/-- Lower bound `0.15 < ρ(4)` for the Table 1 rescaled `k = 4` half-width. -/
theorem rho4_gt : (0.15 : ℝ) < rho4 := by
  rw [rho4_def]; obtain ⟨hlo1, _⟩ := integralI1_four_bounds
  obtain ⟨_, hhi2⟩ := integralI2_four_bounds
  have hpos2 := integralI2_pos 4; rw [lt_div_iff₀ (by positivity)]
  have hcube : integralI2 4 ^ 3 ≤ (66715 / 90000 : ℝ) ^ 3 := pow_le_pow_left₀ hpos2.le hhi2 3
  linarith

/-- Upper bound `ρ(4) < 0.165` for the Table 1 rescaled `k = 4` half-width. -/
theorem rho4_lt : rho4 < (0.165 : ℝ) := by
  rw [rho4_def]; obtain ⟨_, hhi1⟩ := integralI1_four_bounds
  obtain ⟨hlo2, _⟩ := integralI2_four_bounds
  have hpos2 := integralI2_pos 4; rw [div_lt_iff₀ (by positivity)]
  have hcube : (65731 / 90000 : ℝ) ^ 3 ≤ integralI2 4 ^ 3 := pow_le_pow_left₀ (by norm_num) hlo2 3
  linarith

/-- Summary of all Table 1 certified rational enclosures (`arXiv:2605.29958v2`). -/
theorem table1_bounds :
    (0.22 : ℝ) < phiM2 ∧ phiM2 < (0.23 : ℝ) ∧
      (3.5 : ℝ) < rho2 ∧ rho2 < (3.7 : ℝ) ∧
      (4.93 : ℝ) < criticalAlpha ∧ criticalAlpha < (4.94 : ℝ) ∧
      (1.84 : ℝ) < TauCeti.Real.legendreK (1 / Real.sqrt 2) ∧
        TauCeti.Real.legendreK (1 / Real.sqrt 2) < (1.87 : ℝ) ∧
      (5.3 : ℝ) < phiM4 ∧ phiM4 < (5.55 : ℝ) ∧
      (0.15 : ℝ) < rho4 ∧ rho4 < (0.165 : ℝ) :=
  ⟨phiM2_gt, phiM2_lt, rho2_gt, rho2_lt, criticalAlpha_gt, criticalAlpha_lt,
    legendreK_inv_sqrt_two_gt, legendreK_inv_sqrt_two_lt, phiM4_gt, phiM4_lt, rho4_gt, rho4_lt⟩

end

end Papers.arxiv_2605_29958
