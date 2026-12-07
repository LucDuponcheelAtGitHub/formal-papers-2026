module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Miao Lu, Yuxuan Han, Han Zhong, Zhengyuan
   Zhou, Jose Blanchet, "Robust Assortment Optimization from Observational Data",
   arXiv:2602.10696 (v3), https://arxiv.org/abs/2602.10696. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2602_10696.UpperBoundsVary
public import Papers.arxiv_2602_10696.Computation
public import Papers.arxiv_2602_10696.LowerBoundsVary

import PaperLib.Probability.Concentration.MultiplicativeChernoff
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.Probability.Independence.Basic

/-!
# Formalization Notes Counterexamples

This module provides compiling mathematical counterexamples on genuine multinomial logit instances
for every source discrepancy documented in `README.md#formalization-notes` for Lu, Han, Zhong,
Zhou, and Blanchet, *Robust Assortment Optimization from Observational Data* (`arXiv:2602.10696v3`),
proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2602_10696.erratum_curveIntersections_sharp_at_two`,
  `Papers.arxiv_2602_10696.erratum_curveIntersections_infinite_of_equal_rev`: counterexamples for
  Erratum 1 (`lem: intersection`).
* `Papers.arxiv_2602_10696.erratum_varyingDualBound_strict_mono`,
  `Papers.arxiv_2602_10696.erratum_computation_new_epsG_counterexample`: counterexamples for
  Erratum 2 (`thm: computation new`).
* `Papers.arxiv_2602_10696.erratum_const_opt_and_mono_counterexample`,
  `Papers.arxiv_2602_10696.erratum_varying_opt_and_mono_counterexample`: counterexamples for
  Erratum 3 (`lem: optimal condition jin`, `lem:_monotonicity_1`, `lem: optimal condition new`,
  `lem:_monotonicity_2`).
* `Papers.arxiv_2602_10696.erratum_lem_concentration_2_unobserved_item`,
  `Papers.arxiv_2602_10696.erratum_no_purchase_indicator_zero`,
  `Papers.arxiv_2602_10696.erratum_printed_indicator_fails_high_prob`: counterexamples for
  Erratum 4 (`lem:_concentration_2`).
-/

public section

namespace Papers.arxiv_2602_10696

open scoped BigOperators
open MeasureTheory ProbabilityTheory

section Helpers

private lemma log_24_lt_4 : Real.log 24 < 4 := by
  refine (Real.log_lt_iff_lt_exp (by norm_num)).mpr ?_
  have h4 : (24 : ℝ) < (Real.exp 1) ^ 4 := by
    have : (24 : ℝ) < (2.7182818283 : ℝ) ^ 4 := by norm_num
    exact this.trans (pow_lt_pow_left₀ Real.exp_one_gt_d9 (by norm_num) (by norm_num))
  rwa [← Real.exp_nat_mul, Nat.cast_ofNat, mul_one] at h4

private lemma exp_le_inv_one_sub {x : ℝ} (hx : x < 1) : Real.exp x ≤ (1 - x)⁻¹ := by
  have h := Real.add_one_le_exp (-x)
  rw [Real.exp_neg] at h
  exact (le_inv_comm₀ (by linarith : (0 : ℝ) < 1 - x) (Real.exp_pos x)).mp (by linarith)

private lemma exp_quarter_lt_three_halves : Real.exp (1 / 4 : ℝ) < 3 / 2 :=
  (exp_le_inv_one_sub (x := 1 / 4) (by norm_num)).trans_lt (by norm_num)

private lemma exp_eighth_lt_four_thirds : Real.exp (1 / 8 : ℝ) < 4 / 3 :=
  (exp_le_inv_one_sub (x := 1 / 8) (by norm_num)).trans_lt (by norm_num)

private lemma exp_sub_exp_le {a b : ℝ} :
    Real.exp b - Real.exp a ≤ (b - a) * Real.exp b := by
  have h1 := Real.add_one_le_exp (a - b)
  rw [sub_eq_add_neg, Real.exp_add, Real.exp_neg] at h1
  have hb := Real.exp_pos b
  have hmul := mul_le_mul_of_nonneg_right h1 hb.le
  rw [add_mul, one_mul, mul_assoc, inv_mul_cancel₀ hb.ne', mul_one] at hmul
  linarith

private lemma fin2_eq_zero_or_one (x : Fin 2) : x = 0 ∨ x = 1 := by
  fin_cases x
  · left; rfl
  · right; rfl

private lemma fin3_cases (x : Fin 3) : x = 0 ∨ x = 1 ∨ x = 2 := by
  fin_cases x
  · left; rfl
  · right; left; rfl
  · right; right; rfl

private lemma pr2bvObj_le_zero_of_attr_zero {N : ℕ} {r v : Fin N → ℝ} (hv : ∀ i, 0 ≤ v i)
    {vTotVal ρ₀ : ℝ} (hvTot : 0 ≤ vTotVal) (hρ₀ : 0 ≤ ρ₀) (ha : aDagger vTotVal ρ₀ < 1)
    {S : Finset (Fin N)} (hS : ∀ i ∈ S, v i = 0) :
    pr2bvObj r v vTotVal ρ₀ S ≤ 0 := by
  rw [pr2bvObj_def]
  refine csSup_le ⟨0, 0, Set.mem_Ici.mpr le_rfl, varyingDualObj_zero _ _ _ _ _⟩ ?_
  rintro _ ⟨lam, hlam, rfl⟩
  rcases eq_or_lt_of_le (Set.mem_Ici.mp hlam) with rfl | hlam_pos
  · simp
  · rw [varyingDualObj_eq_neg_mul_log hv ha S lam]
    have hsum0 : ∑ i ∈ S, v i * Real.exp (-r i / lam) = 0 :=
      Finset.sum_eq_zero fun i hi ↦ by rw [hS i hi, zero_mul]
    have htot1 : totalAttr v S = 1 := by
      rw [totalAttr_def, Finset.sum_eq_zero hS, add_zero]
    have hden : 0 < totalAttr v S - aDagger vTotVal ρ₀ := by linarith [one_le_totalAttr hv S]
    have hrat : 1 ≤ (1 + ∑ i ∈ S, v i * Real.exp (-r i / lam)) /
        (totalAttr v S - aDagger vTotVal ρ₀) := by
      rw [hsum0, add_zero, htot1, one_le_div (by linarith)]
      linarith [aDagger_nonneg hvTot hρ₀]
    have hlog := Real.log_nonneg hrat
    nlinarith

private lemma singleton_opt_const_two {r v : Fin 2 → ℝ} (hr0 : 0 ≤ r 0) (hr1 : r 0 ≤ r 1)
    (hv : ∀ i, 0 ≤ v i) (hv_eq : v 0 = v 1) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    IsOptAssortment (constRobustRevenue r v hv ρ) 1 ({1} : Finset (Fin 2)) := by
  have hr : ∀ i, 0 ≤ r i := fun i ↦ by
    rcases fin2_eq_zero_or_one i with rfl | rfl <;> linarith
  rw [isOptAssortment_iff]
  refine ⟨by decide, fun S hS ↦ ?_⟩
  rcases S.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
  · rw [constRobustRevenue_empty' hr hv ρ, constRobustRevenue_def]
    exact robustRevenue_nonneg hr _ _
  · obtain ⟨y, rfl⟩ := Finset.card_eq_one.mp (le_antisymm hS (Finset.card_pos.mpr ⟨x, hx⟩))
    rcases fin2_eq_zero_or_one y with rfl | rfl
    · rw [constRobustRevenue_eq_sSup_constDualObj_ici hr hv hρ {0},
        constRobustRevenue_eq_sSup_constDualObj_ici hr hv hρ {1}]
      have hbdd : BddAbove (constDualObj r v ρ {1} '' Set.Ici 0) := by
        rw [show constDualObj r v ρ {1} = pmfDualObj r (mnlPMF v hv {1}) ρ from
          funext fun lam ↦ (pmfDualObj_mnlPMF_eq_constDualObj r v hv ρ {1} lam).symm]
        exact bddAbove_pmfDualObj_ici hr (mnlPMF v hv {1}) hρ
      refine csSup_le ⟨0, 0, Set.mem_Ici.mpr le_rfl, constDualObj_zero _ _ _ _⟩ ?_
      rintro _ ⟨lam, hlam, rfl⟩
      refine le_trans ?_ (le_csSup hbdd ⟨lam, hlam, rfl⟩)
      rcases eq_or_lt_of_le (Set.mem_Ici.mp hlam) with rfl | hlam_pos
      · simp
      · rw [constDualObj_def, constDualObj_def]
        simp only [Finset.sum_singleton]
        have htot : totalAttr v {0} = totalAttr v {1} := by simp [totalAttr_def, hv_eq]
        have hnum_pos : 0 < (1 + v 1 * Real.exp (-r 1 / lam)) / totalAttr v {1} :=
          div_pos (by linarith [mul_nonneg (hv 1) (Real.exp_pos (-r 1 / lam)).le])
            (totalAttr_pos hv {1})
        have hnum_le : (1 + v 1 * Real.exp (-r 1 / lam)) / totalAttr v {1} ≤
            (1 + v 0 * Real.exp (-r 0 / lam)) / totalAttr v {0} := by
          rw [htot]
          refine div_le_div_of_nonneg_right ?_ (totalAttr_pos hv {1}).le
          rw [hv_eq]
          have hexp : Real.exp (-r 1 / lam) ≤ Real.exp (-r 0 / lam) :=
            Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (neg_le_neg hr1) hlam_pos.le)
          nlinarith [hv 1]
        have hlog := Real.log_le_log hnum_pos hnum_le
        nlinarith
    · exact le_rfl

private lemma singleton_opt_const_two_zero {r v : Fin 2 → ℝ} (hr1 : 0 ≤ r 1) (hr0 : r 1 ≤ r 0)
    (hv : ∀ i, 0 ≤ v i) (hv_eq : v 0 = v 1) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    IsOptAssortment (constRobustRevenue r v hv ρ) 1 ({0} : Finset (Fin 2)) := by
  have hr : ∀ i, 0 ≤ r i := fun i ↦ by
    rcases fin2_eq_zero_or_one i with rfl | rfl <;> linarith
  rw [isOptAssortment_iff]
  refine ⟨by decide, fun S hS ↦ ?_⟩
  rcases S.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
  · rw [constRobustRevenue_empty' hr hv ρ, constRobustRevenue_def]
    exact robustRevenue_nonneg hr _ _
  · obtain ⟨y, rfl⟩ := Finset.card_eq_one.mp (le_antisymm hS (Finset.card_pos.mpr ⟨x, hx⟩))
    rcases fin2_eq_zero_or_one y with rfl | rfl
    · exact le_rfl
    · rw [constRobustRevenue_eq_sSup_constDualObj_ici hr hv hρ {1},
        constRobustRevenue_eq_sSup_constDualObj_ici hr hv hρ {0}]
      have hbdd : BddAbove (constDualObj r v ρ {0} '' Set.Ici 0) := by
        rw [show constDualObj r v ρ {0} = pmfDualObj r (mnlPMF v hv {0}) ρ from
          funext fun lam ↦ (pmfDualObj_mnlPMF_eq_constDualObj r v hv ρ {0} lam).symm]
        exact bddAbove_pmfDualObj_ici hr (mnlPMF v hv {0}) hρ
      refine csSup_le ⟨0, 0, Set.mem_Ici.mpr le_rfl, constDualObj_zero _ _ _ _⟩ ?_
      rintro _ ⟨lam, hlam, rfl⟩
      refine le_trans ?_ (le_csSup hbdd ⟨lam, hlam, rfl⟩)
      rcases eq_or_lt_of_le (Set.mem_Ici.mp hlam) with rfl | hlam_pos
      · simp
      · rw [constDualObj_def, constDualObj_def]
        simp only [Finset.sum_singleton]
        have htot : totalAttr v {1} = totalAttr v {0} := by simp [totalAttr_def, hv_eq]
        have hnum_pos : 0 < (1 + v 0 * Real.exp (-r 0 / lam)) / totalAttr v {0} :=
          div_pos (by linarith [mul_nonneg (hv 0) (Real.exp_pos (-r 0 / lam)).le])
            (totalAttr_pos hv {0})
        have hnum_le : (1 + v 0 * Real.exp (-r 0 / lam)) / totalAttr v {0} ≤
            (1 + v 1 * Real.exp (-r 1 / lam)) / totalAttr v {1} := by
          rw [htot]
          refine div_le_div_of_nonneg_right ?_ (totalAttr_pos hv {0}).le
          rw [← hv_eq]
          have hexp : Real.exp (-r 0 / lam) ≤ Real.exp (-r 1 / lam) :=
            Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (neg_le_neg hr0) hlam_pos.le)
          nlinarith [hv 0]
        have hlog := Real.log_le_log hnum_pos hnum_le
        nlinarith

private lemma witness_cov_const_seq :
    let v : Fin 2 → ℝ := ![1, 1]
    let S_seq : Fin 10000 → Finset (Fin 2) := fun _ ↦ {1}
    HasItemwiseCoverage v 1 1 (1 / 4) S_seq {1} := by
  intro v S_seq
  rw [hasItemwiseCoverage_iff]
  intro i hi
  rw [Finset.mem_singleton] at hi
  subst hi
  have hvi : v 1 = 1 := by simp [v]
  have hobs : (obsCount S_seq 1 : ℝ) = 10000 := by simp [obsCount_def, S_seq]
  rw [hvi, hobs]
  norm_num
  nlinarith [log_24_lt_4]

end Helpers

section ErrataCounterexamples

/-- **Erratum 1a (`lem: intersection`, `tex/appendix/computation.tex:140–142`)**: even with
`0 < v_i`, `t < r_i`, and pairwise distinct `(v_i, r_i)`, the number of intersection points can
equal `N(N - 1)/2` rather than being strictly less (`N = 2, t = 0, v = ![2, 1], r = ![1, 3]`). -/
theorem erratum_curveIntersections_sharp_at_two :
    let v : Fin 2 → ℝ := ![2, 1]
    let r : Fin 2 → ℝ := ![1, 3]
    (∀ i, 0 < v i) ∧ (∀ i, (0 : ℝ) < r i) ∧ (v 0, r 0) ≠ (v 1, r 1) ∧
      (curveIntersections v r 1 0 Finset.univ).ncard = 2 * (2 - 1) / 2 ∧
      ¬ ((curveIntersections v r 1 0 Finset.univ).ncard < 2 * (2 - 1) / 2) := by
  intro v r
  have h1 := curveIntersections_ncard_eq_one_two
  dsimp only at h1 ⊢
  refine ⟨fun i ↦ by rcases fin2_eq_zero_or_one i with rfl | rfl <;> norm_num [v],
    fun i ↦ by rcases fin2_eq_zero_or_one i with rfl | rfl <;> norm_num [r],
    by norm_num [v, r], by rw [h1], by rw [h1]; norm_num⟩

/-- **Erratum 1b (`lem: intersection`, `tex/appendix/computation.tex:140–142`)**: without requiring
`r_i > t` and pairwise distinct `(v_i, r_i)`, the intersection set on `(0, ∞)` can be infinite
(`N = 2, t = 0, v = ![1, 1], r = ![0, 0]`). -/
theorem erratum_curveIntersections_infinite_of_equal_rev :
    let v : Fin 2 → ℝ := ![1, 1]
    let r : Fin 2 → ℝ := ![0, 0]
    (∀ i, 0 < v i) ∧ (∀ i, (0 : ℝ) ≤ r i) ∧
      curveIntersections v r 1 0 Finset.univ = Set.Ioi 0 ∧
      (curveIntersections v r 1 0 Finset.univ).Infinite := by
  intro v r
  have heq : curveIntersections v r 1 0 Finset.univ = Set.Ioi 0 := by
    ext lam
    rw [mem_curveIntersections, Set.mem_Ioi]
    refine ⟨fun h ↦ h.1, fun hlam ↦ ⟨hlam, 0, Finset.mem_univ _, 1, Finset.mem_univ _,
      by decide, by simp [gCurveShift_def, v, r]⟩⟩
  exact ⟨fun i ↦ by rcases fin2_eq_zero_or_one i with rfl | rfl <;> norm_num [v],
    fun i ↦ by rcases fin2_eq_zero_or_one i with rfl | rfl <;> norm_num [r],
    heq, heq ▸ Set.Ioi_infinite (0 : ℝ)⟩

/-- **Erratum 2a (`thm: computation new`, `tex/appendix/computation.tex:271, 324`)**: `B(S, v)` is
strictly increasing (not decreasing) in `S` whenever `v(S) > 0`, so `B(∅, v) < B([N], v)`. -/
theorem erratum_varyingDualBound_strict_mono :
    let v : Fin 1 → ℝ := ![2]
    let ρ₀ : ℝ := Real.log (3 / (2 + 1 / 10 ^ 5))
    0 < ρ₀ ∧ aDagger (vTot v) ρ₀ < 1 ∧
      varyingDualBound 1 v (vTot v) ρ₀ ∅ < varyingDualBound 1 v (vTot v) ρ₀ Finset.univ := by
  intro v ρ₀
  have hρ₀ : 0 < ρ₀ := Real.log_pos (by norm_num)
  have hvTot : vTot v = 2 := by simp [vTot_def, v]
  have ha : aDagger (vTot v) ρ₀ = 1 - 1 / 10 ^ 5 := by
    rw [aDagger_def, hvTot, Real.exp_neg, Real.exp_log (by norm_num)]
    norm_num
  have hlt1 : aDagger (vTot v) ρ₀ < 1 := by rw [ha]; norm_num
  have hB0 : varyingDualBound 1 v (vTot v) ρ₀ ∅ = 1 / Real.log (10 ^ 5 : ℝ) := by
    rw [varyingDualBound_def, totalAttr_empty, ha]
    congr 2; norm_num
  have hB1 : varyingDualBound 1 v (vTot v) ρ₀ Finset.univ =
      1 / Real.log (3 / (2 + 1 / 10 ^ 5)) := by
    rw [varyingDualBound_def, ha, totalAttr_def]
    simp only [Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, Finset.sum_singleton, v,
      Matrix.cons_val_zero]
    congr 2; norm_num
  rw [hB0, hB1]
  refine ⟨hρ₀, hlt1, one_div_lt_one_div_of_lt (Real.log_pos (by norm_num)) ?_⟩
  exact Real.log_lt_log (by norm_num) (by norm_num)

/-- **Erratum 2b (`thm: computation new`, `tex/appendix/computation.tex:271, 324–327`)**:
setting `epsG = v₀ * eps / (4 * B(∅, v))` violates the key bisection step
`G(R_star) - G(R_star - eps / 4) ≥ epsG` on the genuine instance `N = 1, K = 1, v₁ = 2, r₁ = 1,
a† = 1 - 10⁻⁵`, `eps = 1 / 100 < R_star / 2`. -/
theorem erratum_computation_new_epsG_counterexample :
    let r : Fin 1 → ℝ := ![1]
    let v : Fin 1 → ℝ := ![2]
    let ρ₀ : ℝ := Real.log (3 / (2 + 1 / 10 ^ 5))
    let B := varyingDualBound 1 v (vTot v) ρ₀
    let R_star := optAssortmentValue (pr2bvObj r v (vTot v) ρ₀) 1
    let eps : ℝ := 1 / 100
    aDagger (vTot v) ρ₀ < 1 ∧ 0 < R_star ∧ eps < R_star / 2 ∧ R_star ≤ 1 / 4 ∧
      gMinFun v r 1 B 1 R_star - gMinFun v r 1 B 1 (R_star - eps / 4) <
        1 * eps / (4 * B ∅) := by
  intro r v ρ₀ B R_star eps
  have hr : ∀ i, 0 ≤ r i := fun i ↦ by rw [Subsingleton.elim i 0]; norm_num [r]
  have hrm : ∀ i, r i ≤ (1 : ℝ) := fun i ↦ by rw [Subsingleton.elim i 0]; norm_num [r]
  have hv : ∀ i, 0 ≤ v i := fun i ↦ by rw [Subsingleton.elim i 0]; norm_num [v]
  have hρ₀ : 0 < ρ₀ := Real.log_pos (by norm_num)
  have hvTot : vTot v = 2 := by simp [vTot_def, v]
  have ha_eq : aDagger (vTot v) ρ₀ = 1 - 1 / 10 ^ 5 := by
    rw [aDagger_def, hvTot, Real.exp_neg, Real.exp_log (by norm_num)]
    norm_num
  have ha : aDagger (vTot v) ρ₀ < 1 := by rw [ha_eq]; norm_num
  have hB_pos : ∀ S, 0 < B S := fun S ↦ varyingDualBound_pos one_pos hv (vTot_nonneg hv) hρ₀ ha S
  have htot0 : totalAttr v {0} = 3 := by simp [totalAttr_def, v]; norm_num
  have hR_lo : 1 / 5 < R_star := by
    have hdual : 1 / 5 < varyingDualObj r v (vTot v) ρ₀ {0} (1 / 2) := by
      rw [varyingDualObj_eq_neg_mul_log hv ha {0} (1 / 2), htot0, ha_eq]
      have hexp2 : Real.exp (-2 : ℝ) < 1 / 7 := by
        rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos 2) (by norm_num),
          show (1 / 7 : ℝ)⁻¹ = 7 by norm_num]
        have h7 : (7 : ℝ) < (Real.exp 1) ^ 2 := by
          have : (7 : ℝ) < (2.7182818283 : ℝ) ^ 2 := by norm_num
          exact this.trans (pow_lt_pow_left₀ Real.exp_one_gt_d9 (by norm_num) (by norm_num))
        rwa [← Real.exp_nat_mul, Nat.cast_ofNat, mul_one] at h7
      have hnum_lt : 1 + ∑ i ∈ ({0} : Finset (Fin 1)), v i * Real.exp (-r i / (1 / 2)) < 9 / 7 := by
        simp only [Finset.sum_singleton, v, r, Matrix.cons_val_zero]; norm_num; linarith
      have hden_ge : (2 : ℝ) ≤ 3 - (1 - 1 / 10 ^ 5) := by norm_num
      have hrat_lt : (1 + ∑ i ∈ ({0} : Finset (Fin 1)), v i * Real.exp (-r i / (1 / 2))) /
          (3 - (1 - 1 / 10 ^ 5)) < 9 / 14 := by
        calc _ < (9 / 7 : ℝ) / (3 - (1 - 1 / 10 ^ 5)) :=
              div_lt_div_of_pos_right hnum_lt (by norm_num)
          _ ≤ (9 / 7 : ℝ) / 2 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hden_ge
          _ = 9 / 14 := by norm_num
      have hnum_pos : 0 < (1 + ∑ i ∈ ({0} : Finset (Fin 1)), v i * Real.exp (-r i / (1 / 2))) /
          (3 - (1 - 1 / 10 ^ 5)) :=
        div_pos (by linarith [Finset.sum_nonneg fun i (_ : i ∈ ({0} : Finset (Fin 1))) ↦
          mul_nonneg (hv i) (Real.exp_pos (-r i / (1 / 2))).le]) (by norm_num)
      have hexp_inv : (9 / 14 : ℝ) < Real.exp (-(2 / 5 : ℝ)) := by
        have h10 : Real.exp (1 / 10 : ℝ) ≤ 10 / 9 :=
          (exp_le_inv_one_sub (x := 1 / 10) (by norm_num)).trans (by norm_num)
        have h4 : Real.exp (2 / 5 : ℝ) ≤ (10 / 9 : ℝ) ^ 4 := by
          have hpow := pow_le_pow_left₀ (Real.exp_pos _).le h10 4
          rwa [← Real.exp_nat_mul, Nat.cast_ofNat, show (4 : ℝ) * (1 / 10) = 2 / 5 by norm_num]
            at hpow
        have hinv : ((10 / 9 : ℝ) ^ 4)⁻¹ ≤ Real.exp (-(2 / 5 : ℝ)) := by
          rw [Real.exp_neg]; exact inv_anti₀ (Real.exp_pos _) h4
        linarith [show (9 / 14 : ℝ) < ((10 / 9 : ℝ) ^ 4)⁻¹ by norm_num]
      have hlog_lt := (Real.log_lt_iff_lt_exp hnum_pos).mpr (lt_trans hrat_lt hexp_inv)
      linarith
    exact lt_of_lt_of_le hdual (le_trans
      (varyingDualObj_le_pr2bvObj hr hv (vTot_nonneg hv) hρ₀.le ha {0} (by norm_num))
      (le_optAssortmentValue _ (by decide)))
  have hR_hi : R_star ≤ 1 / 4 := by
    obtain ⟨S_opt, hS_opt⟩ := exists_isOptAssortment (pr2bvObj r v (vTot v) ρ₀) 1
    dsimp only [R_star]
    rw [← hS_opt.obj_eq_optAssortmentValue, pr2bvObj_def]
    refine csSup_le ⟨0, 0, Set.mem_Ici.mpr le_rfl, varyingDualObj_zero _ _ _ _ _⟩ ?_
    rintro _ ⟨lam, hlam, rfl⟩
    rcases eq_or_lt_of_le (Set.mem_Ici.mp hlam) with rfl | hlam_pos
    · norm_num
    · have hS_sub : S_opt = ∅ ∨ S_opt = {0} := by
        rcases S_opt.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
        · exact Or.inl rfl
        · right; ext y
          rw [Subsingleton.elim y 0, Finset.mem_singleton, eq_self, iff_true]
          exact Subsingleton.elim x 0 ▸ hx
      rcases hS_sub with rfl | rfl
      · have h0 := pr2bvObj_le_zero_of_attr_zero hv (vTot_nonneg hv) hρ₀.le ha
          (r := r) (S := ∅) (fun _ hi ↦ absurd hi (Finset.notMem_empty _))
        have hle := varyingDualObj_le_pr2bvObj hr hv (vTot_nonneg hv) hρ₀.le ha ∅ hlam
        linarith
      · rw [varyingDualObj_eq_neg_mul_log hv ha {0} lam, htot0, ha_eq]
        set u : ℝ := Real.exp (-(1 / (4 * lam)))
        have hu_pos : 0 < u := Real.exp_pos _
        have hu_le : u ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
        have hu4 : Real.exp (-r 0 / lam) = u ^ 4 := by
          simp only [u, r, Matrix.cons_val_zero]
          rw [← Real.exp_nat_mul]; congr 1; ring
        have hpoly : (2 + 1 / 10 ^ 5 : ℝ) * u ≤ 1 + 2 * u ^ 4 := by
          have hid : 1 + 2 * u ^ 4 - (2 + 1 / 10 ^ 5 : ℝ) * u =
              2 * (u - 5 / 8) ^ 2 * (u ^ 2 + 5 / 4 * u + 75 / 64) +
                (346 / 4096 - (3 / 64 + 1 / 10 ^ 5) * u) := by ring
          have ht1 : 0 ≤ 2 * (u - 5 / 8) ^ 2 * (u ^ 2 + 5 / 4 * u + 75 / 64) :=
            mul_nonneg (mul_nonneg zero_le_two (sq_nonneg _)) (by nlinarith)
          have ht2 : (3 / 64 + 1 / 10 ^ 5 : ℝ) * u ≤ 3 / 64 + 1 / 10 ^ 5 :=
            mul_le_of_le_one_right (by norm_num) hu_le
          linarith
        have hnum_ge : Real.exp (-(1 / 4 : ℝ) / lam) ≤
            (1 + ∑ i ∈ ({0} : Finset (Fin 1)), v i * Real.exp (-r i / lam)) /
              (3 - (1 - 1 / 10 ^ 5)) := by
          rw [Finset.sum_singleton, le_div_iff₀ (by norm_num : (0 : ℝ) < 3 - (1 - 1 / 10 ^ 5)),
            show -(1 / 4 : ℝ) / lam = -(1 / (4 * lam)) by ring]
          change u * (3 - (1 - 1 / 10 ^ 5)) ≤ 1 + v 0 * Real.exp (-r 0 / lam)
          rw [hu4]; simp only [v, Matrix.cons_val_zero]; linarith
        have hlog := Real.log_le_log (Real.exp_pos _) hnum_ge
        rw [Real.log_exp] at hlog
        have hmul := mul_le_mul_of_nonneg_left hlog hlam_pos.le
        rw [mul_div_cancel₀ (-(1 / 4 : ℝ)) hlam_pos.ne'] at hmul
        linarith
  have heps_lt : eps < R_star / 2 := by dsimp only [eps]; linarith
  let t' := R_star - eps / 4
  have ht'_lo : 79 / 400 < t' := by dsimp only [t', eps]; linarith
  have ht'_hi : t' ≤ 1 / 4 := by dsimp only [t', eps]; linarith
  have ht'_pos : 0 < t' := by linarith
  obtain ⟨S', _, hS'_card, lam', hlam', hG_eq⟩ := exists_gAssortmentShift_eq_gMinOver
    (P := fun _ _ ↦ True) hv hr 1 hB_pos 1 ht'_pos trivial
  rw [← gMinFun_def] at hG_eq
  have hR_neg : gMinFun v r 1 B 1 R_star ≤ -aDagger (vTot v) ρ₀ := by
    rw [← gMinVarying_def]
    exact (gMinVarying_le_iff_le_opt hr one_pos hrm hv (vTot_nonneg hv) hρ₀ ha 1
      (by linarith)).mpr le_rfl
  have hGt'_neg : gMinFun v r 1 B 1 t' < 0 := by
    have hle := gMinOver_mono (r := r) (P := fun _ _ ↦ True) hv zero_le_one (hB_pos ∅) 1
      (by dsimp only [t', eps]; linarith : t' ≤ R_star) trivial fun _ h ↦ h
    rw [← gMinFun_def, ← gMinFun_def] at hle
    rw [ha_eq] at hR_neg
    linarith
  have hS'_eq : S' = {0} := by
    rcases S'.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
    · exfalso
      rw [← hG_eq, gAssortmentShift_empty] at hGt'_neg
      have hexp1 : 1 ≤ Real.exp (t' / lam') :=
        Real.one_le_exp (div_nonneg ht'_pos.le hlam'.1.le)
      linarith
    · ext y
      rw [Subsingleton.elim y 0, Finset.mem_singleton, eq_self, iff_true]
      exact Subsingleton.elim x 0 ▸ hx
  have hlam'_ge : (2 / 5 : ℝ) ≤ lam' := by
    by_contra hlt_lam; push Not at hlt_lam
    have hexp_half : (3 : ℝ) / 2 < Real.exp (1 / 2 : ℝ) := by
      have h2 : (9 : ℝ) / 4 < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
      nlinarith [Real.exp_pos (1 / 2 : ℝ), show Real.exp 1 = Real.exp (1 / 2) * Real.exp (1 / 2) by
        rw [← Real.exp_add]; congr 1; ring]
    have hB0_gt : (2 / 5 : ℝ) ≤ B {0} := by
      dsimp only [B]; rw [varyingDualBound_def, htot0, ha_eq]
      have hlog_lt : Real.log (3 / (3 - (1 - 1 / 10 ^ 5))) < 1 / 2 :=
        (Real.log_lt_iff_lt_exp (by norm_num)).mpr (lt_trans (by norm_num) hexp_half)
      have hlog_pos : 0 < Real.log (3 / (3 - (1 - 1 / 10 ^ 5))) := Real.log_pos (by norm_num)
      rw [le_div_iff₀ hlog_pos]; linarith
    have hanti : StrictAntiOn (fun l ↦ gAssortmentShift v r 1 t' l {0})
        (Set.Icc lam' (2 / 5 : ℝ)) := by
      refine strictAntiOn_of_deriv_neg (convex_Icc _ _)
        (fun l hl ↦ (continuousAt_gAssortmentShift v r 1 t'
          (lt_of_lt_of_le hlam'.1 hl.1).ne' {0}).continuousWithinAt) fun l hl ↦ ?_
      rw [interior_Icc] at hl
      have hl_pos : 0 < l := hlam'.1.trans hl.1
      rw [(hasDerivAt_gAssortmentShift v r 1 t' {0} hl_pos.ne').deriv]
      refine div_neg_of_neg_of_pos ?_ (sq_pos_of_pos hl_pos)
      rw [gDerivNumer_def, Finset.sum_singleton]
      have hid : -t' * Real.exp (t' / l) + v 0 * (r 0 - t') * Real.exp ((t' - r 0) / l) =
          Real.exp (t' / l) * (-t' + 2 * (1 - t') * Real.exp (-1 / l)) := by
        simp only [v, r, Matrix.cons_val_zero]
        rw [show (t' - 1) / l = t' / l + -1 / l by ring, Real.exp_add]; ring
      rw [hid]
      refine mul_neg_of_pos_of_neg (Real.exp_pos _) ?_
      have hexp5 : (144 : ℝ) < Real.exp 5 := by
        have : (144 : ℝ) < (2.7182818283 : ℝ) ^ 5 := by norm_num
        have h5 := this.trans (pow_lt_pow_left₀ Real.exp_one_gt_d9 (by norm_num) (by norm_num))
        rwa [← Real.exp_nat_mul, Nat.cast_ofNat, mul_one] at h5
      have hexp25 : (12 : ℝ) < Real.exp (5 / 2 : ℝ) := by
        nlinarith [Real.exp_pos (5 / 2 : ℝ), show Real.exp 5 =
          Real.exp (5 / 2) * Real.exp (5 / 2) by rw [← Real.exp_add]; congr 1; ring]
      have hinv_l : (5 / 2 : ℝ) ≤ 1 / l :=
        (le_div_iff₀ hl_pos).mpr (by linarith [hl.2])
      have hexp_neg : Real.exp (-1 / l) < 1 / 12 := by
        rw [show (-1 : ℝ) / l = -(1 / l) by ring, Real.exp_neg,
          inv_lt_comm₀ (Real.exp_pos _) (by norm_num), show (1 / 12 : ℝ)⁻¹ = 12 by norm_num]
        exact lt_of_lt_of_le hexp25 (Real.exp_le_exp.mpr hinv_l)
      nlinarith
    have hlt_min := hanti ⟨le_rfl, hlt_lam.le⟩ ⟨hlt_lam.le, le_rfl⟩ hlt_lam
    have hmem_min : gMinFun v r 1 B 1 t' ≤ gAssortmentShift v r 1 t' (2 / 5 : ℝ) {0} := by
      rw [gMinFun_def]
      exact gMinOver_le_of_mem (P := fun _ _ ↦ True) hv zero_le_one trivial (by decide)
        ⟨by norm_num, hB0_gt⟩
    dsimp only at hlt_min
    have hG_eq' : gAssortmentShift v r 1 t' lam' {0} = gMinFun v r 1 B 1 t' := by
      rwa [hS'_eq] at hG_eq
    linarith
  have hup_R : gMinFun v r 1 B 1 R_star ≤ gAssortmentShift v r 1 R_star lam' {0} := by
    rw [gMinFun_def, ← hS'_eq]
    exact gMinOver_le_of_mem (P := fun _ _ ↦ True) hv zero_le_one trivial hS'_card hlam'
  have hdiff_le : gMinFun v r 1 B 1 R_star - gMinFun v r 1 B 1 t' ≤
      (39 / 4 : ℝ) * (eps / 4) := by
    have hsub := sub_le_sub_right hup_R (gMinFun v r 1 B 1 t')
    have hGt'_eq : gMinFun v r 1 B 1 t' =
        (Real.exp (t' / lam') - 1) + 2 * (Real.exp ((t' - r 0) / lam') - 1) := by
      rw [← hG_eq, hS'_eq, gAssortmentShift_def, Finset.sum_singleton, gCurveShift_def]; rfl
    rw [gAssortmentShift_def, Finset.sum_singleton, gCurveShift_def] at hsub
    have h1 : Real.exp (R_star / lam') - Real.exp (t' / lam') ≤
        (R_star / lam' - t' / lam') * Real.exp (R_star / lam') := exp_sub_exp_le
    have h2 : Real.exp ((R_star - r 0) / lam') - Real.exp ((t' - r 0) / lam') ≤
        ((R_star - r 0) / lam' - (t' - r 0) / lam') * Real.exp ((R_star - r 0) / lam') :=
      exp_sub_exp_le
    have hexp58 : Real.exp (5 / 8 : ℝ) < 19 / 10 := by
      have h5 : Real.exp 5 < (19 / 10 : ℝ) ^ 8 := by
        have h1' := pow_lt_pow_left₀ Real.exp_one_lt_d9 (Real.exp_pos 1).le (by norm_num : 5 ≠ 0)
        rw [← Real.exp_nat_mul, Nat.cast_ofNat, mul_one] at h1'
        exact h1'.trans (by norm_num)
      have hpow : (Real.exp (5 / 8 : ℝ)) ^ 8 < (19 / 10 : ℝ) ^ 8 := by
        rwa [← Real.exp_nat_mul, Nat.cast_ofNat, show (8 : ℝ) * (5 / 8) = 5 by norm_num]
      exact lt_of_pow_lt_pow_left₀ 8 (by norm_num) hpow
    have he1 : Real.exp (R_star / lam') ≤ 19 / 10 :=
      (Real.exp_le_exp.mpr ((div_le_div_iff₀ hlam'.1 (by norm_num)).mpr (by nlinarith))).trans
        hexp58.le
    have he2 : Real.exp ((R_star - r 0) / lam') ≤ 1 := by
      rw [Real.exp_le_one_iff]; simp only [r, Matrix.cons_val_zero]
      exact div_nonpos_of_nonpos_of_nonneg (by linarith) hlam'.1.le
    have hinv_lam : (1 : ℝ) / lam' ≤ 5 / 2 :=
      (div_le_div_iff₀ hlam'.1 (by norm_num)).mpr (by linarith)
    have h_step1 : Real.exp (R_star / lam') - Real.exp (t' / lam') ≤ (19 / 4 : ℝ) * (eps / 4) := by
      have hr_sub : R_star / lam' - t' / lam' = (eps / 4) * (1 / lam') := by
        dsimp only [t']; ring
      rw [hr_sub] at h1
      calc _ ≤ (eps / 4) * (1 / lam') * Real.exp (R_star / lam') := h1
        _ ≤ (eps / 4) * (5 / 2) * (19 / 10) := by
            exact mul_le_mul (mul_le_mul_of_nonneg_left hinv_lam (by dsimp only [eps]; norm_num))
              he1 (Real.exp_pos _).le (by dsimp only [eps]; norm_num)
        _ = (19 / 4 : ℝ) * (eps / 4) := by ring
    have h_step2 : Real.exp ((R_star - r 0) / lam') - Real.exp ((t' - r 0) / lam') ≤
        (5 / 2 : ℝ) * (eps / 4) := by
      have hr_sub : (R_star - r 0) / lam' - (t' - r 0) / lam' = (eps / 4) * (1 / lam') := by
        dsimp only [t']; ring
      rw [hr_sub] at h2
      calc _ ≤ (eps / 4) * (1 / lam') * Real.exp ((R_star - r 0) / lam') := h2
        _ ≤ (eps / 4) * (5 / 2) * 1 := by
            exact mul_le_mul (mul_le_mul_of_nonneg_left hinv_lam (by dsimp only [eps]; norm_num))
              he2 (Real.exp_pos _).le (by dsimp only [eps]; norm_num)
        _ = (5 / 2 : ℝ) * (eps / 4) := by ring
    have hv0 : v 0 = 2 := rfl
    calc gMinFun v r 1 B 1 R_star - gMinFun v r 1 B 1 t'
        ≤ (Real.exp (R_star / lam') - Real.exp (t' / lam')) +
            2 * (Real.exp ((R_star - r 0) / lam') - Real.exp ((t' - r 0) / lam')) := by
          rw [hv0] at hsub; linarith [hsub, hGt'_eq]
      _ ≤ (19 / 4 : ℝ) * (eps / 4) + 2 * ((5 / 2 : ℝ) * (eps / 4)) := by linarith
      _ = (39 / 4 : ℝ) * (eps / 4) := by ring
  have hB0_eq : B ∅ = 1 / Real.log (10 ^ 5 : ℝ) := by
    dsimp only [B]; rw [varyingDualBound_def, totalAttr_empty, ha_eq]; congr 2; norm_num
  have hlog10_gt : 11 < Real.log (10 ^ 5 : ℝ) := by
    refine (Real.lt_log_iff_exp_lt (by norm_num)).mpr ?_
    have h11 := pow_lt_pow_left₀ Real.exp_one_lt_d9 (Real.exp_pos 1).le (by norm_num : 11 ≠ 0)
    rw [← Real.exp_nat_mul, Nat.cast_ofNat, mul_one] at h11
    exact h11.trans (by norm_num)
  have hepsG_gt : (11 : ℝ) * (eps / 4) < 1 * eps / (4 * B ∅) := by
    rw [hB0_eq, show 1 * eps / (4 * (1 / Real.log (10 ^ 5 : ℝ))) =
      Real.log (10 ^ 5 : ℝ) * (eps / 4) by
        field_simp [(Real.log_pos (by norm_num : (1 : ℝ) < 10 ^ 5)).ne']]
    exact mul_lt_mul_of_pos_right hlog10_gt (by dsimp only [eps]; norm_num)
  refine ⟨ha, by linarith, heps_lt, hR_hi, ?_⟩
  change gMinFun v r 1 B 1 R_star - gMinFun v r 1 B 1 t' < _
  linarith

/-- **Erratum 3a (`lem: optimal condition jin`, `lem:_monotonicity_1`, `lem:_monotonicity_1_main`,
`tex/appendix/lemmas.tex:3–69`)**: without requiring `0 < v j` for `j ∈ S⋆`, an optimal robust
assortment `S⋆` for Example 1 (`0 < ρ`) can contain an item `j` with `v j = 0, r j = 0` violating
`r j ≥ R_ρ(S⋆; v) + λ⋆ ρ`, and `v ≤ v'` can reverse the inequality
`R_ρ(S⋆; v') < R_ρ(S⋆; v)`. -/
theorem erratum_const_opt_and_mono_counterexample :
    let r : Fin 2 → ℝ := ![10, 0]
    let v : Fin 2 → ℝ := ![1, 0]
    let v' : Fin 2 → ℝ := ![1, 10]
    let hv : ∀ i, 0 ≤ v i := fun i ↦ by
      rcases fin2_eq_zero_or_one i with rfl | rfl <;> norm_num [v]
    let hv' : ∀ i, 0 ≤ v' i := fun i ↦ by
      rcases fin2_eq_zero_or_one i with rfl | rfl <;> norm_num [v']
    let ρ : ℝ := 1 / 4
    let S_star : Finset (Fin 2) := {0, 1}
    (∀ i, v i ≤ v' i) ∧
      IsOptAssortment (constRobustRevenue r v hv ρ) 2 S_star ∧
      (1 : Fin 2) ∈ S_star ∧
      (∀ lam : ℝ, 0 ≤ lam → r 1 < constRobustRevenue r v hv ρ S_star + lam * ρ) ∧
      constRobustRevenue r v' hv' ρ S_star < constRobustRevenue r v hv ρ S_star := by
  intro r v v' hv hv' ρ S_star
  have hr : ∀ i, 0 ≤ r i := fun i ↦ by
    rcases fin2_eq_zero_or_one i with rfl | rfl <;> norm_num [r]
  have hv_le : ∀ i, v i ≤ v' i := fun i ↦ by
    rcases fin2_eq_zero_or_one i with rfl | rfl <;> norm_num [v, v']
  have heq_01_0 : constRobustRevenue r v hv ρ S_star = constRobustRevenue r v hv ρ {0} := by
    have hpmf : mnlPMF v hv S_star = mnlPMF v hv {0} := by
      ext z
      rw [mnlPMF_apply, mnlPMF_apply]
      congr 1
      have hv1 : v 1 = 0 := rfl
      have htot : totalAttr v S_star = totalAttr v {0} := by
        rw [totalAttr_def, totalAttr_def]
        dsimp only [S_star]
        rw [Finset.sum_pair (by decide : (0 : Fin 2) ≠ 1), Finset.sum_singleton, hv1, add_zero]
      refine Fin.cases ?_ (fun i ↦ ?_) z
      · rw [mnlWeight_zero, mnlWeight_zero, htot]
      · rcases fin2_eq_zero_or_one i with rfl | rfl
        · rw [mnlWeight_succ_eq_ite, mnlWeight_succ_eq_ite,
            ite_eq_left_iff.mpr (fun h ↦ absurd (by decide : (0 : Fin 2) ∈ S_star) h),
            ite_eq_left_iff.mpr (fun h ↦ absurd (Finset.mem_singleton_self 0) h), htot]
        · rw [mnlWeight_succ_eq_ite, mnlWeight_succ_eq_ite,
            ite_eq_left_iff.mpr (fun h ↦ absurd (by decide : (1 : Fin 2) ∈ S_star) h),
            ite_eq_right_iff.mpr (by decide), hv1, zero_div]
    rw [constRobustRevenue_def, hpmf, ← constRobustRevenue_def]
  have hrev_gt1 : 1 < constRobustRevenue r v hv ρ {0} := by
    have hdual : 1 < constDualObj r v ρ {0} 4 := by
      rw [constDualObj_def, totalAttr_def, Finset.sum_singleton, Finset.sum_singleton]
      simp only [v, r, Matrix.cons_val_zero, one_mul, ρ]
      have hexp52 : Real.exp (-(5 / 2) : ℝ) < 1 / 12 := by
        have h5 : (144 : ℝ) < Real.exp 5 := by
          have : (144 : ℝ) < (2.7182818283 : ℝ) ^ 5 := by norm_num
          have h5' := this.trans (pow_lt_pow_left₀ Real.exp_one_gt_d9 (by norm_num) (by norm_num))
          rwa [← Real.exp_nat_mul, Nat.cast_ofNat, mul_one] at h5'
        have h25 : (12 : ℝ) < Real.exp (5 / 2 : ℝ) := by
          nlinarith [Real.exp_pos (5 / 2 : ℝ), show Real.exp 5 =
            Real.exp (5 / 2) * Real.exp (5 / 2) by rw [← Real.exp_add]; congr 1; ring]
        rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos _) (by norm_num),
          show (1 / 12 : ℝ)⁻¹ = 12 by norm_num]
        exact h25
      have hexp_half : Real.exp (1 / 2 : ℝ) < 7 / 4 := by
        have h1 : Real.exp 1 < (7 / 4 : ℝ) ^ 2 := Real.exp_one_lt_d9.trans (by norm_num)
        have hsq : Real.exp (1 / 2 : ℝ) * Real.exp (1 / 2 : ℝ) = Real.exp 1 := by
          rw [← Real.exp_add]; norm_num
        nlinarith [Real.exp_pos (1 / 2 : ℝ)]
      have harg_lt : (1 + Real.exp (-10 / 4 : ℝ)) / (1 + 1) < Real.exp (-(1 / 2 : ℝ)) := by
        have hexp_inv : (7 / 4 : ℝ)⁻¹ < Real.exp (-(1 / 2 : ℝ)) := by
          rw [Real.exp_neg]; exact inv_strictAnti₀ (Real.exp_pos _) hexp_half
        rw [show (-10 : ℝ) / 4 = -(5 / 2) by norm_num]
        linarith
      have hlog := (Real.log_lt_iff_lt_exp (by positivity)).mpr harg_lt
      linarith
    exact lt_of_lt_of_le hdual (constDualObj_le_constRobustRevenue hr hv (by norm_num)
      (by norm_num) {0})
  have hopt : IsOptAssortment (constRobustRevenue r v hv ρ) 2 S_star := by
    rw [isOptAssortment_iff]
    refine ⟨by decide, fun S _ ↦ ?_⟩
    rw [heq_01_0]
    have hpmf_zero : ∀ A : Finset (Fin 2), (0 : Fin 2) ∉ A →
        mnlPMF v hv A = mnlPMF v hv ∅ := fun A hA ↦ by
      ext z
      have hA_sub : A = ∅ ∨ A = {1} := by
        by_cases h1 : (1 : Fin 2) ∈ A
        · right; ext x; rcases fin2_eq_zero_or_one x with rfl | rfl <;> simp [hA, h1]
        · left; ext x; rcases fin2_eq_zero_or_one x with rfl | rfl <;> simp [hA, h1]
      rcases hA_sub with rfl | rfl
      · rfl
      · rw [mnlPMF_apply, mnlPMF_apply]
        congr 1
        have hv1 : v 1 = 0 := rfl
        have htot : totalAttr v {1} = totalAttr v ∅ := by
          rw [totalAttr_def, totalAttr_def, Finset.sum_singleton, Finset.sum_empty, hv1, add_zero]
        refine Fin.cases ?_ (fun i ↦ ?_) z
        · rw [mnlWeight_zero, mnlWeight_zero, htot]
        · rcases fin2_eq_zero_or_one i with rfl | rfl
          · rw [mnlWeight_succ_eq_ite, mnlWeight_succ_eq_ite,
              ite_eq_right_iff.mpr (by decide),
              ite_eq_right_iff.mpr (fun h ↦ absurd h (Finset.notMem_empty 0))]
          · rw [mnlWeight_succ_eq_ite, mnlWeight_succ_eq_ite,
              ite_eq_left_iff.mpr (fun h ↦ absurd (Finset.mem_singleton_self 1) h),
              ite_eq_right_iff.mpr (fun h ↦ absurd h (Finset.notMem_empty 1)), hv1, zero_div]
    by_cases h0 : (0 : Fin 2) ∈ S
    · have hS_eq : S = {0} ∨ S = {0, 1} := by
        by_cases h1 : (1 : Fin 2) ∈ S
        · right; ext x; rcases fin2_eq_zero_or_one x with rfl | rfl <;> simp [h0, h1]
        · left; ext x; rcases fin2_eq_zero_or_one x with rfl | rfl <;> simp [h0, h1]
      rcases hS_eq with rfl | rfl
      · exact le_rfl
      · exact heq_01_0.le
    · rw [constRobustRevenue_def, hpmf_zero S h0, ← constRobustRevenue_def,
        constRobustRevenue_empty' hr hv ρ]
      linarith
  have hv'_le : constRobustRevenue r v' hv' ρ S_star ≤ 5 / 6 := by
    have h1 : constRobustRevenue r v' hv' ρ S_star ≤ expectedRevenue r (mnlPMF v' hv' S_star) := by
      rw [constRobustRevenue_def]
      exact robustRevenue_le_expectedRevenue hr (self_mem_klBall _ _)
    have hexp_eq : expectedRevenue r (mnlPMF v' hv' S_star) = 5 / 6 := by
      rw [expectedRevenue_def, Fin.sum_univ_two]
      simp only [Fin.isValue, toReal_mnlPMF_apply,
        mnlWeight_succ_of_mem _ (by decide : (0 : Fin 2) ∈ S_star),
        mnlWeight_succ_of_mem _ (by decide : (1 : Fin 2) ∈ S_star),
        totalAttr_def, S_star, v', r]
      norm_num
    linarith
  refine ⟨hv_le, hopt, by decide, fun lam hlam ↦ ?_, by linarith⟩
  have hr1 : r 1 = 0 := rfl
  nlinarith [show (0 : ℝ) ≤ ρ from by norm_num]

/-- **Erratum 3b (`lem: optimal condition new`, `lem:_monotonicity_2`,
`tex/appendix/lemmas.tex:72–164`)**: without requiring `0 < v j` for `j ∈ S⋆`, an optimal
assortment `S⋆` for Example 2 (`pr2bvObj`, `0 < ρ₀`) can contain `j` with `v j = 0, r j = 0`
violating the optimal-item inequality, and `v ≤ v'` can reverse monotonicity. -/
theorem erratum_varying_opt_and_mono_counterexample :
    let r : Fin 2 → ℝ := ![10, 0]
    let v : Fin 2 → ℝ := ![1, 0]
    let v' : Fin 2 → ℝ := ![1, 10]
    let ρ₀ : ℝ := 1 / 10
    let vTotVal : ℝ := 1
    let S_star : Finset (Fin 2) := {0, 1}
    aDagger vTotVal ρ₀ < 1 ∧
      (∀ i, v i ≤ v' i) ∧
      IsOptAssortment (pr2bvObj r v vTotVal ρ₀) 2 S_star ∧
      (1 : Fin 2) ∈ S_star ∧
      (∃ lamStar ∈ Set.Icc 0 (varyingDualBound 10 v vTotVal ρ₀ S_star),
        varyingDualObj r v vTotVal ρ₀ S_star lamStar = pr2bvObj r v vTotVal ρ₀ S_star ∧
        r 1 < -lamStar * Real.log ((Real.exp ρ₀ *
            (1 + ∑ i ∈ S_star, v i * Real.exp (-r i / lamStar))) /
          (Real.exp ρ₀ * totalAttr v S_star - (Real.exp ρ₀ - 1) * (1 + vTotVal)))) ∧
      pr2bvObj r v' vTotVal ρ₀ S_star < pr2bvObj r v vTotVal ρ₀ S_star := by
  intro r v v' ρ₀ vTotVal S_star
  have hv : ∀ i, 0 ≤ v i := fun i ↦ by
    rcases fin2_eq_zero_or_one i with rfl | rfl <;> norm_num [v]
  have hv' : ∀ i, 0 ≤ v' i := fun i ↦ by
    rcases fin2_eq_zero_or_one i with rfl | rfl <;> norm_num [v']
  have hr : ∀ i, 0 ≤ r i := fun i ↦ by
    rcases fin2_eq_zero_or_one i with rfl | rfl <;> norm_num [r]
  have hrm : ∀ i, r i ≤ (10 : ℝ) := fun i ↦ by
    rcases fin2_eq_zero_or_one i with rfl | rfl <;> norm_num [r]
  have hv_le : ∀ i, v i ≤ v' i := fun i ↦ by
    rcases fin2_eq_zero_or_one i with rfl | rfl <;> norm_num [v, v']
  have ha_le : aDagger vTotVal ρ₀ ≤ 1 / 5 := by
    rw [aDagger_def]
    have hexp := Real.add_one_le_exp (-(1 / 10 : ℝ))
    dsimp only [vTotVal, ρ₀]
    linarith
  have ha : aDagger vTotVal ρ₀ < 1 := by linarith
  have ha0 : 0 ≤ aDagger vTotVal ρ₀ := aDagger_nonneg (by norm_num) (by norm_num)
  have hdual_eq : ∀ lam, varyingDualObj r v vTotVal ρ₀ S_star lam =
      varyingDualObj r v vTotVal ρ₀ {0} lam := fun lam ↦ by
    rw [varyingDualObj_eq_neg_mul_log hv ha S_star lam,
      varyingDualObj_eq_neg_mul_log hv ha {0} lam]
    have hv1 : v 1 = 0 := rfl
    have hsum : ∑ i ∈ S_star, v i * Real.exp (-r i / lam) =
        ∑ i ∈ ({0} : Finset (Fin 2)), v i * Real.exp (-r i / lam) := by
      dsimp only [S_star]
      rw [Finset.sum_pair (by decide : (0 : Fin 2) ≠ 1), Finset.sum_singleton, hv1, zero_mul,
        add_zero]
    have htot : totalAttr v S_star = totalAttr v {0} := by
      rw [totalAttr_def, totalAttr_def]
      dsimp only [S_star]
      rw [Finset.sum_pair (by decide : (0 : Fin 2) ≠ 1), Finset.sum_singleton, hv1, add_zero]
    rw [hsum, htot]
  have hobj_eq : pr2bvObj r v vTotVal ρ₀ S_star = pr2bvObj r v vTotVal ρ₀ {0} := by
    rw [pr2bvObj_def, pr2bvObj_def]
    congr 1; ext y; simp only [Set.mem_image, hdual_eq]
  have hrev_gt1 : 1 < pr2bvObj r v vTotVal ρ₀ {0} := by
    have hdual : 1 < varyingDualObj r v vTotVal ρ₀ {0} 4 := by
      rw [varyingDualObj_eq_neg_mul_log hv ha {0} 4, Finset.sum_singleton]
      have htot0 : totalAttr v {0} = 2 := by
        rw [totalAttr_def, Finset.sum_singleton]
        have hv0 : v 0 = 1 := rfl
        rw [hv0]; norm_num
      have hr0 : r 0 = 10 := rfl
      have hv0 : v 0 = 1 := rfl
      rw [htot0, hr0, hv0, one_mul, show (-10 : ℝ) / 4 = -(5 / 2) by norm_num]
      have hexp52 : Real.exp (-(5 / 2) : ℝ) < 1 / 12 := by
        have h5 : (144 : ℝ) < Real.exp 5 := by
          have : (144 : ℝ) < (2.7182818283 : ℝ) ^ 5 := by norm_num
          have h5' := this.trans (pow_lt_pow_left₀ Real.exp_one_gt_d9 (by norm_num) (by norm_num))
          rwa [← Real.exp_nat_mul, Nat.cast_ofNat, mul_one] at h5'
        have h25 : (12 : ℝ) < Real.exp (5 / 2 : ℝ) := by
          nlinarith [Real.exp_pos (5 / 2 : ℝ), show Real.exp 5 =
            Real.exp (5 / 2) * Real.exp (5 / 2) by rw [← Real.exp_add]; congr 1; ring]
        rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos _) (by norm_num),
          show (1 / 12 : ℝ)⁻¹ = 12 by norm_num]
        exact h25
      have hnum_lt : (1 + Real.exp (-(5 / 2) : ℝ)) / (2 - aDagger vTotVal ρ₀) < 65 / 108 := by
        have hden_ge : (9 / 5 : ℝ) ≤ 2 - aDagger vTotVal ρ₀ := by linarith
        calc (1 + Real.exp (-(5 / 2) : ℝ)) / (2 - aDagger vTotVal ρ₀)
            < (1 + 1 / 12 : ℝ) / (2 - aDagger vTotVal ρ₀) :=
              div_lt_div_of_pos_right (by linarith) (by linarith)
          _ ≤ (1 + 1 / 12 : ℝ) / (9 / 5) :=
              div_le_div_of_nonneg_left (by norm_num) (by norm_num) hden_ge
          _ = 65 / 108 := by norm_num
      have hexp_inv : (2 / 3 : ℝ) < Real.exp (-(1 / 4 : ℝ)) := by
        rw [Real.exp_neg]
        have h := inv_strictAnti₀ (Real.exp_pos (1 / 4 : ℝ)) exp_quarter_lt_three_halves
        linarith [show (3 / 2 : ℝ)⁻¹ = 2 / 3 by norm_num]
      have hpos : 0 < (1 + Real.exp (-(5 / 2) : ℝ)) / (2 - aDagger vTotVal ρ₀) :=
        div_pos (by linarith [Real.exp_pos (-(5 / 2) : ℝ)]) (by linarith)
      have hlog := (Real.log_lt_iff_lt_exp hpos).mpr (by linarith : _ < Real.exp (-(1 / 4 : ℝ)))
      linarith
    exact lt_of_lt_of_le hdual
      (varyingDualObj_le_pr2bvObj hr hv (by norm_num) (by norm_num) ha {0} (by norm_num))
  have hopt : IsOptAssortment (pr2bvObj r v vTotVal ρ₀) 2 S_star := by
    rw [isOptAssortment_iff]
    refine ⟨by decide, fun S _ ↦ ?_⟩
    rw [hobj_eq]
    by_cases h0 : (0 : Fin 2) ∈ S
    · have hS_eq : S = {0} ∨ S = {0, 1} := by
        by_cases h1 : (1 : Fin 2) ∈ S
        · right; ext x; rcases fin2_eq_zero_or_one x with rfl | rfl <;> simp [h0, h1]
        · left; ext x; rcases fin2_eq_zero_or_one x with rfl | rfl <;> simp [h0, h1]
      rcases hS_eq with rfl | rfl
      · exact le_rfl
      · exact hobj_eq.le
    · have hS_zero : ∀ i ∈ S, v i = 0 := fun i hi ↦ by
        rcases fin2_eq_zero_or_one i with rfl | rfl
        · exact absurd hi h0
        · rfl
      have hle0 := pr2bvObj_le_zero_of_attr_zero (r := r) hv (by norm_num) (by norm_num) ha hS_zero
      linarith
  obtain ⟨lamStar, hlam, heq⟩ := exists_mem_Icc_varyingDualObj_eq_pr2bvObj hr (by norm_num) hrm hv
    (by norm_num) (by norm_num : (0 : ℝ) < ρ₀) ha S_star
  have hr1_lt : r 1 < -lamStar * Real.log ((Real.exp ρ₀ *
      (1 + ∑ i ∈ S_star, v i * Real.exp (-r i / lamStar))) /
    (Real.exp ρ₀ * totalAttr v S_star - (Real.exp ρ₀ - 1) * (1 + vTotVal))) := by
    rw [neg_mul_log_exp_div_eq vTotVal ρ₀ S_star lamStar,
      ← varyingDualObj_eq_neg_mul_log hv ha S_star lamStar, heq, hobj_eq]
    have hr1 : r 1 = 0 := rfl
    linarith
  have hv'_le : pr2bvObj r v' vTotVal ρ₀ S_star ≤ 10 / 11 := by
    rw [pr2bvObj_def]
    refine csSup_le ⟨0, 0, Set.mem_Ici.mpr le_rfl, varyingDualObj_zero _ _ _ _ _⟩ ?_
    rintro _ ⟨lam, hlam, rfl⟩
    rcases eq_or_lt_of_le (Set.mem_Ici.mp hlam) with rfl | hlam_pos
    · norm_num
    · rw [varyingDualObj_eq_neg_mul_log hv' ha S_star lam]
      have hsum_v' : 1 + ∑ i ∈ S_star, v' i * Real.exp (-r i / lam) =
          11 + Real.exp (-10 / lam) := by
        dsimp only [S_star]
        rw [Finset.sum_pair (by decide : (0 : Fin 2) ≠ 1)]
        have hv'0 : v' 0 = 1 := rfl
        have hv'1 : v' 1 = 10 := rfl
        have hr0 : r 0 = 10 := rfl
        have hr1 : r 1 = 0 := rfl
        rw [hv'0, hv'1, hr0, hr1]
        norm_num; ring
      have htot_v' : totalAttr v' S_star = 12 := by
        rw [totalAttr_def]
        dsimp only [S_star]
        rw [Finset.sum_pair (by decide : (0 : Fin 2) ≠ 1)]
        have hv'0 : v' 0 = 1 := rfl
        have hv'1 : v' 1 = 10 := rfl
        rw [hv'0, hv'1]; norm_num
      rw [hsum_v', htot_v']
      have hinv : (11 + Real.exp (-10 / lam)) / (12 - aDagger vTotVal ρ₀) =
          ((12 - aDagger vTotVal ρ₀) / (11 + Real.exp (-10 / lam)))⁻¹ := (inv_div _ _).symm
      rw [hinv, Real.log_inv, neg_mul_neg]
      have hexp0 : 0 < Real.exp (-10 / lam) := Real.exp_pos _
      by_cases hlam10 : lam ≤ 10
      · have hle_12_11 : (12 - aDagger vTotVal ρ₀) / (11 + Real.exp (-10 / lam)) ≤ 12 / 11 :=
          (div_le_div_of_nonneg_right (by linarith) (by positivity)).trans
            (div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith))
        have hlog_le : Real.log ((12 - aDagger vTotVal ρ₀) / (11 + Real.exp (-10 / lam))) ≤
            1 / 11 := by
          calc Real.log ((12 - aDagger vTotVal ρ₀) / (11 + Real.exp (-10 / lam)))
              ≤ Real.log (12 / 11) :=
                Real.log_le_log (div_pos (by linarith) (by positivity)) hle_12_11
            _ ≤ 12 / 11 - 1 := Real.log_le_sub_one_of_pos (by norm_num)
            _ = 1 / 11 := by norm_num
        nlinarith
      · push Not at hlam10
        have hexp_ge : 1 - 10 / lam ≤ Real.exp (-10 / lam) := by
          linarith [Real.add_one_le_exp (-10 / lam), show (-10 : ℝ) / lam = -(10 / lam) by ring]
        have hden_gt : 11 < 12 - 10 / lam := by
          have : 10 / lam < 1 := (div_lt_one hlam_pos).mpr hlam10
          linarith
        have hden_le : 12 - 10 / lam ≤ 11 + Real.exp (-10 / lam) := by linarith
        have hle_ratio : (12 - aDagger vTotVal ρ₀) / (11 + Real.exp (-10 / lam)) ≤
            12 / (12 - 10 / lam) :=
          (div_le_div_of_nonneg_right (by linarith) (by positivity)).trans
            (div_le_div_of_nonneg_left (by norm_num) (by linarith) hden_le)
        have hlog_le : Real.log ((12 - aDagger vTotVal ρ₀) / (11 + Real.exp (-10 / lam))) ≤
            (10 / lam) / 11 := by
          calc Real.log ((12 - aDagger vTotVal ρ₀) / (11 + Real.exp (-10 / lam)))
              ≤ Real.log (12 / (12 - 10 / lam)) :=
                Real.log_le_log (div_pos (by linarith) (by positivity)) hle_ratio
            _ ≤ 12 / (12 - 10 / lam) - 1 :=
                Real.log_le_sub_one_of_pos (div_pos (by norm_num) (by linarith))
            _ = (10 / lam) / (12 - 10 / lam) := by
                rw [div_sub_one (by linarith : 12 - 10 / lam ≠ 0), sub_sub_cancel]
            _ ≤ (10 / lam) / 11 :=
                div_le_div_of_nonneg_left (by positivity) (by norm_num) hden_gt.le
        calc lam * Real.log ((12 - aDagger vTotVal ρ₀) / (11 + Real.exp (-10 / lam)))
            ≤ lam * ((10 / lam) / 11) := mul_le_mul_of_nonneg_left hlog_le hlam_pos.le
          _ = 10 / 11 := by field_simp [hlam_pos.ne']
  exact ⟨ha, hv_le, hopt, by decide, ⟨lamStar, hlam, heq, hr1_lt⟩, by linarith⟩

/-- **Erratum 4a (`lem:_concentration_2`, `tex/appendix/lemmas.tex:182–195`)**: the literal claim
that `v_i ≤ 2 v_i^{LCB}` holds for *all* items `i ∈ [N]` fails on any unobserved item `i ∉ S⋆`
under `HasItemwiseCoverage` (`N = 2, K = 1, S_k ≡ {1}, S⋆ = {1}`). -/
theorem erratum_lem_concentration_2_unobserved_item :
    let r : Fin 2 → ℝ := ![1, 2]
    let v : Fin 2 → ℝ := ![1, 1]
    let hv : ∀ i, 0 ≤ v i := fun i ↦ by
      rcases fin2_eq_zero_or_one i with rfl | rfl <;> norm_num [v]
    let S_seq : Fin 10000 → Finset (Fin 2) := fun _ ↦ {1}
    let η := Real.log (3 * ((2 : ℕ) : ℝ) / (1 / 4 : ℝ))
    IsOptAssortment (constRobustRevenue r v hv (1 / 2)) 1 {1} ∧
      HasItemwiseCoverage v 1 1 (1 / 4) S_seq {1} ∧
      (∀ choices : Fin 10000 → Fin 3,
        vLCB S_seq choices η 0 = 0 ∧
        ¬ (v 0 ≤ 2 * vLCB S_seq choices η 0) ∧
        effectiveWeight v S_seq 0 = 0) ∧
      (datasetMeasure v hv S_seq).real
        {choices : Fin 10000 → Fin 3 | ∀ i : Fin 2, v i ≤ 2 * vLCB S_seq choices η i} <
        1 - 2 * (1 / 4 : ℝ) := by
  intro r v hv S_seq η
  have hopt : IsOptAssortment (constRobustRevenue r v hv (1 / 2)) 1 {1} :=
    singleton_opt_const_two (by norm_num [r]) (by norm_num [r]) hv (by norm_num [v]) (by norm_num)
  have hcov : HasItemwiseCoverage v 1 1 (1 / 4) S_seq {1} := witness_cov_const_seq
  have hzero : ∀ choices : Fin 10000 → Fin 3,
      vLCB S_seq choices η 0 = 0 ∧ ¬ (v 0 ≤ 2 * vLCB S_seq choices η 0) ∧
        effectiveWeight v S_seq 0 = 0 := fun choices ↦ by
    have hτ : tauZeroCount S_seq choices 0 = 0 := by
      rw [tauZeroCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro k _; simp [S_seq]
    have hvLCB0 : vLCB S_seq choices η 0 = 0 := by simp [vLCB_def, pLCB_def, hτ]
    have hnot : ¬ (v 0 ≤ 2 * vLCB S_seq choices η 0) := by
      rw [hvLCB0]; norm_num [v]
    have hW0 : effectiveWeight v S_seq 0 = 0 := by
      rw [effectiveWeight_def]
      exact Finset.sum_eq_zero fun k _ ↦ by simp [S_seq]
    exact ⟨hvLCB0, hnot, hW0⟩
  have hemp : {choices : Fin 10000 → Fin 3 |
      ∀ i : Fin 2, v i ≤ 2 * vLCB S_seq choices η i} = ∅ := by
    ext choices
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_forall]
    exact ⟨0, (hzero choices).2.1⟩
  rw [hemp, measureReal_empty]
  exact ⟨hopt, hcov, hzero, by norm_num⟩

/-- **Erratum 4b (`lem:_concentration_2`, `tex/appendix/lemmas.tex:189, 218, 222`, vanishing
no-purchase indicator)**: reading the printed indicator `1{i_k ∈ S_k}` literally (with `0` the
no-purchase outcome outside `S_k`), on the all-no-purchase trajectory `choices ≡ 0` — a
`ValidChoices` outcome of strictly positive probability — the printed denominator vanishes while
`effectiveWeight v S_seq 1 = 5000 > 0`. -/
theorem erratum_no_purchase_indicator_zero :
    let r : Fin 2 → ℝ := ![1, 2]
    let v : Fin 2 → ℝ := ![1, 1]
    let hv : ∀ i, 0 ≤ v i := fun i ↦ by
      rcases fin2_eq_zero_or_one i with rfl | rfl <;> norm_num [v]
    let S_seq : Fin 10000 → Finset (Fin 2) := fun _ ↦ {1}
    let choices : Fin 10000 → Fin 3 := fun _ ↦ 0
    IsOptAssortment (constRobustRevenue r v hv (1 / 2)) 1 {1} ∧
      HasItemwiseCoverage v 1 1 (1 / 4) S_seq {1} ∧
      ValidChoices S_seq choices ∧
      0 < (datasetMeasure v hv S_seq).real {choices} ∧
      0 < effectiveWeight v S_seq 1 ∧
      ∑ k : Fin 10000,
        (if choices k ∈ (S_seq k).map ⟨Fin.succ, Fin.succ_injective _⟩
          then (totalAttr v (S_seq k))⁻¹ else 0) = 0 := by
  intro r v hv S_seq choices
  have hopt : IsOptAssortment (constRobustRevenue r v hv (1 / 2)) 1 {1} :=
    singleton_opt_const_two (by norm_num [r]) (by norm_num [r]) hv (by norm_num [v]) (by norm_num)
  have hcov : HasItemwiseCoverage v 1 1 (1 / 4) S_seq {1} := witness_cov_const_seq
  have hval : ValidChoices S_seq choices := by
    rw [validChoices_iff]
    intro k i hk
    exact absurd hk.symm (Fin.succ_ne_zero i)
  have hmeas_pos : 0 < (datasetMeasure v hv S_seq).real {choices} := by
    rw [measureReal_def]
    refine ENNReal.toReal_pos ?_ (measure_ne_top _ _)
    have hpi : ({choices} : Set (Fin 10000 → Fin 3)) = Set.univ.pi fun _ ↦ ({0} : Set (Fin 3)) := by
      ext c; simp [funext_iff, choices]
    rw [hpi, datasetMeasure_def, Measure.pi_pi]
    refine Finset.prod_ne_zero_iff.mpr fun k _ ↦ ?_
    rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
    exact mnlPMF_apply_zero_ne_zero v hv (S_seq k)
  have hW_pos : 0 < effectiveWeight v S_seq 1 := by
    rw [effectiveWeight_def]
    have hterm : ∀ k : Fin 10000,
        (if (1 : Fin 2) ∈ S_seq k then (totalAttr v (S_seq k))⁻¹ else 0) = 1 / 2 := fun k ↦ by
      simp [S_seq, totalAttr_def, v]
      norm_num
    rw [Finset.sum_congr rfl fun k _ ↦ hterm k, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    norm_num
  have hsum_zero : ∑ k : Fin 10000,
      (if choices k ∈ (S_seq k).map ⟨Fin.succ, Fin.succ_injective _⟩
        then (totalAttr v (S_seq k))⁻¹ else 0) = 0 :=
    Finset.sum_eq_zero fun k _ ↦ by simp [choices, Fin.succ_ne_zero]
  exact ⟨hopt, hcov, hval, hmeas_pos, hW_pos, hsum_zero⟩

private def err4bSwap0 (x : Fin 3) : Fin 3 :=
  if x = 0 then (0 : Fin 2).succ else if x = (0 : Fin 2).succ then 0 else x

private def err4bSigma (c : Fin (4100 + 16000000) → Fin 3) (k : Fin (4100 + 16000000)) :
    Fin 3 :=
  if (k : ℕ) < 4100 then err4bSwap0 (c k) else c k

private lemma err4bSigma_inv (c : Fin (4100 + 16000000) → Fin 3) :
    err4bSigma (err4bSigma c) = c := by
  have hswap0 : ∀ x, err4bSwap0 (err4bSwap0 x) = x := fun x ↦ by fin_cases x <;> rfl
  funext k; dsimp only [err4bSigma]; split_ifs <;> [exact hswap0 (c k); rfl]

private lemma err4bSigma_valid
    (S_seq : Fin (4100 + 16000000) → Finset (Fin 2))
    (hS_lt : ∀ k : Fin (4100 + 16000000), (k : ℕ) < 4100 → S_seq k = {0})
    (c : Fin (4100 + 16000000) → Fin 3) :
    ValidChoices S_seq (err4bSigma c) ↔ ValidChoices S_seq c := by
  have hσ_lt : ∀ x (k : Fin (4100 + 16000000)),
      (k : ℕ) < 4100 → err4bSigma x k = err4bSwap0 (x k) :=
    fun _ _ hk ↦ ite_eq_left_iff.mpr fun h ↦ absurd hk h
  have hσ_ge : ∀ x (k : Fin (4100 + 16000000)),
      ¬ (k : ℕ) < 4100 → err4bSigma x k = x k :=
    fun _ _ hk ↦ ite_eq_right_iff.mpr fun h ↦ absurd h hk
  simp only [validChoices_iff]
  refine ⟨fun h k i hk ↦ ?_, fun h k i hk ↦ ?_⟩
  · by_cases hk0 : (k : ℕ) < 4100
    · have hkS : S_seq k = {0} := hS_lt k hk0
      rw [hkS, Finset.mem_singleton]
      rcases fin2_eq_zero_or_one i with rfl | rfl
      · rfl
      · exfalso
        have hσk : err4bSigma c k = (1 : Fin 2).succ := by rw [hσ_lt c k hk0, hk]; rfl
        have hmem := h k 1 hσk
        simp [hkS] at hmem
    · exact h k i (by rw [hσ_ge c k hk0]; exact hk)
  · by_cases hk0 : (k : ℕ) < 4100
    · have hkS : S_seq k = {0} := hS_lt k hk0
      rw [hkS, Finset.mem_singleton]
      rcases fin2_eq_zero_or_one i with rfl | rfl
      · rfl
      · exfalso
        have hck : c k = (1 : Fin 2).succ := by
          rw [hσ_lt c k hk0] at hk
          rcases fin3_cases (c k) with hcx | hcx | hcx <;> simp [err4bSwap0, hcx] at hk
          exact hcx
        have hmem := h k 1 hck
        simp [hkS] at hmem
    · exact h k i (by rw [hσ_ge c k hk0] at hk; exact hk)

private lemma err4bSigma_sum
    (S_seq : Fin (4100 + 16000000) → Finset (Fin 2))
    (hS_lt : ∀ k : Fin (4100 + 16000000), (k : ℕ) < 4100 → S_seq k = {0})
    (hS_ge : ∀ k : Fin (4100 + 16000000), ¬ (k : ℕ) < 4100 → S_seq k = {1})
    (c : Fin (4100 + 16000000) → Fin 3) (hc : ValidChoices S_seq c) :
    tauCount c 0 + tauCount (err4bSigma c) 0 = 4100 := by
  have hσ_lt : ∀ x (k : Fin (4100 + 16000000)),
      (k : ℕ) < 4100 → err4bSigma x k = err4bSwap0 (x k) :=
    fun _ _ hk ↦ ite_eq_left_iff.mpr fun h ↦ absurd hk h
  have hσ_ge : ∀ x (k : Fin (4100 + 16000000)),
      ¬ (k : ℕ) < 4100 → err4bSigma x k = x k :=
    fun _ _ hk ↦ ite_eq_right_iff.mpr fun h ↦ absurd h hk
  rw [validChoices_iff] at hc
  let A := Finset.univ.filter fun k : Fin (4100 + 16000000) ↦ (k : ℕ) < 4100
  have hA_card : A.card = 4100 := by
    have hbij : A.card = (Finset.univ : Finset (Fin 4100)).card :=
      Finset.card_bij (fun k hk ↦ ⟨k.1, (Finset.mem_filter.mp hk).2⟩)
        (fun _ _ ↦ Finset.mem_univ _)
        (fun _ _ _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h))
        (fun j _ ↦ ⟨⟨j.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩,
          Fin.ext rfl⟩)
    simpa using hbij
  have hτ₁ : (Finset.univ.filter fun k ↦ c k = (0 : Fin 2).succ) =
      A.filter fun k ↦ c k = (0 : Fin 2).succ := by
    ext k; simp only [A, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨fun h ↦ ⟨?_, h⟩, fun h ↦ h.2⟩
    by_contra hge
    have hS : S_seq k = {1} := hS_ge k hge
    have hmem := hc k 0 h
    simp [hS] at hmem
  have hτ₂ : (Finset.univ.filter fun k ↦ err4bSigma c k = (0 : Fin 2).succ) =
      A.filter fun k ↦ c k ≠ (0 : Fin 2).succ := by
    ext k; simp only [A, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨fun h ↦ ?_, fun ⟨hk0, hne⟩ ↦ ?_⟩
    · have hk0 : (k : ℕ) < 4100 := by
        by_contra hge
        have hS : S_seq k = {1} := hS_ge k hge
        rw [hσ_ge c k hge] at h
        have hmem := hc k 0 h
        simp [hS] at hmem
      refine ⟨hk0, ?_⟩
      rw [hσ_lt c k hk0] at h
      rcases fin3_cases (c k) with hcx | hcx | hcx <;> simp [err4bSwap0, hcx] at h ⊢
    · have hS : S_seq k = {0} := hS_lt k hk0
      have hc1 : c k ≠ (1 : Fin 2).succ := fun h1 ↦ by
        have hmem := hc k 1 h1; simp [hS] at hmem
      have hc0 : c k = 0 := by
        rcases fin3_cases (c k) with hcx | hcx | hcx
        · exact hcx
        · exact absurd hcx hne
        · exact absurd hcx hc1
      rw [hσ_lt c k hk0, hc0]; rfl
  rw [tauCount_def, tauCount_def, hτ₁, hτ₂, ← Finset.card_union_of_disjoint
    (Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h2 h1)]
  refine (congrArg Finset.card ?_).trans hA_card
  ext k; simp only [Finset.mem_union, Finset.mem_filter]
  exact ⟨fun h ↦ h.elim And.left And.left, fun hk ↦
    if hc0 : c k = (0 : Fin 2).succ then Or.inl ⟨hk, hc0⟩ else Or.inr ⟨hk, hc0⟩⟩

private lemma err4bSigma_preimage_real (v : Fin 2 → ℝ) (hv : ∀ i, 0 ≤ v i) (hv0 : v 0 = 1)
    (S_seq : Fin (4100 + 16000000) → Finset (Fin 2))
    (hS_lt : ∀ k : Fin (4100 + 16000000), (k : ℕ) < 4100 → S_seq k = {0})
    (B : Set (Fin (4100 + 16000000) → Fin 3)) (hB : MeasurableSet B) :
    (datasetMeasure v hv S_seq).real (err4bSigma ⁻¹' B) =
      (datasetMeasure v hv S_seq).real B := by
  let fk : Fin (4100 + 16000000) → Fin 3 → Fin 3 := fun k x ↦
    if (k : ℕ) < 4100 then err4bSwap0 x else x
  have hmeas_σ : Measurable err4bSigma :=
    Measurable.of_eval (f := err4bSigma) fun k ↦
      show Measurable fun c : Fin (4100 + 16000000) → Fin 3 ↦ fk k (c k) from
        (Measurable.of_discrete (f := fk k)).comp (measurable_pi_apply k)
  have hmap_k : ∀ k : Fin (4100 + 16000000),
      ((mnlPMF v hv (S_seq k)).toMeasure).map (fk k) = (mnlPMF v hv (S_seq k)).toMeasure := by
    intro k
    by_cases hk0 : (k : ℕ) < 4100
    · have hS : S_seq k = {0} := hS_lt k hk0
      have hfk : fk k = err4bSwap0 := funext fun x ↦ ite_eq_left_iff.mpr fun h ↦ absurd hk0 h
      rw [hfk]
      refine Measure.ext fun s _ ↦ ?_
      classical
      rw [Measure.map_apply Measurable.of_discrete (Set.toFinite s).measurableSet,
        ← (Set.toFinite (err4bSwap0 ⁻¹' s)).coe_toFinset, ← sum_measure_singleton,
        ← (Set.toFinite s).coe_toFinset, ← sum_measure_singleton]
      have hswap0 : ∀ x, err4bSwap0 (err4bSwap0 x) = x := fun x ↦ by fin_cases x <;> rfl
      refine Finset.sum_bij (fun x _ ↦ err4bSwap0 x) ?_ ?_ ?_ ?_
      · intro x hx; simpa using hx
      · intro x₁ _ x₂ _ h; have h' := congrArg err4bSwap0 h; rwa [hswap0, hswap0] at h'
      · intro y hy; exact ⟨err4bSwap0 y, by simpa [hswap0] using hy, hswap0 y⟩
      · intro x _
        rw [hS, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
          PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), mnlPMF_apply, mnlPMF_apply]
        congr 1
        rcases fin3_cases x with rfl | rfl | rfl
        · rw [show err4bSwap0 0 = (0 : Fin 2).succ from rfl,
            mnlWeight_succ_of_mem v (Finset.mem_singleton_self 0), mnlWeight_zero, hv0]
        · rw [show (1 : Fin 3) = (0 : Fin 2).succ from rfl,
            show err4bSwap0 (0 : Fin 2).succ = 0 from rfl,
            mnlWeight_zero, mnlWeight_succ_of_mem v (Finset.mem_singleton_self 0), hv0]
        · rw [show err4bSwap0 2 = 2 from rfl]
    · have hfk : fk k = id := funext fun x ↦ ite_eq_right_iff.mpr fun h ↦ absurd h hk0
      rw [hfk, Measure.map_id]
  have hmap_pi : (datasetMeasure v hv S_seq).map err4bSigma = datasetMeasure v hv S_seq := by
    rw [datasetMeasure_def]
    change (Measure.pi fun k ↦ (mnlPMF v hv (S_seq k)).toMeasure).map (fun c k ↦ fk k (c k)) = _
    rw [Measure.pi_map_pi fun k ↦ Measurable.of_discrete.aemeasurable]
    congr 1; funext k; exact hmap_k k
  rw [measureReal_def, measureReal_def, ← Measure.map_apply hmeas_σ hB, hmap_pi]

private lemma err4b_bad1_prob (v : Fin 2 → ℝ) (hv : ∀ i, 0 ≤ v i) (hv0 : v 0 = 1)
    (S_seq : Fin (4100 + 16000000) → Finset (Fin 2))
    (hS_lt : ∀ k : Fin (4100 + 16000000), (k : ℕ) < 4100 → S_seq k = {0})
    (hS_ge : ∀ k : Fin (4100 + 16000000), ¬ (k : ℕ) < 4100 → S_seq k = {1}) :
    1 / 2 ≤ (datasetMeasure v hv S_seq).real
      {c : Fin (4100 + 16000000) → Fin 3 | ValidChoices S_seq c ∧ tauCount c 0 ≤ 2050} := by
  let μ := datasetMeasure v hv S_seq
  have huniv : μ.real Set.univ = 1 := by
    rw [measureReal_def, measure_univ, ENNReal.toReal_one]
  let Bad₁ : Set (Fin (4100 + 16000000) → Fin 3) :=
    {c | ValidChoices S_seq c ∧ tauCount c 0 ≤ 2050}
  have hcover : {c : Fin (4100 + 16000000) → Fin 3 | ValidChoices S_seq c} ⊆
      Bad₁ ∪ err4bSigma ⁻¹' Bad₁ := by
    intro c hc
    by_cases hle : tauCount c 0 ≤ 2050
    · exact Or.inl ⟨hc, hle⟩
    · right
      refine ⟨(err4bSigma_valid S_seq hS_lt c).mpr hc, ?_⟩
      have hsum := err4bSigma_sum S_seq hS_lt hS_ge c hc
      omega
  have hpre_eq : μ.real (err4bSigma ⁻¹' Bad₁) = μ.real Bad₁ :=
    err4bSigma_preimage_real v hv hv0 S_seq hS_lt Bad₁ (Set.toFinite _).measurableSet
  have hval1 : μ.real {c : Fin (4100 + 16000000) → Fin 3 | ValidChoices S_seq c} = 1 := by
    have hcomp : {c : Fin (4100 + 16000000) → Fin 3 | ValidChoices S_seq c} =
        {c | ¬ ValidChoices S_seq c}ᶜ := by
      ext c; simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_not]
    have hnull : μ {c | ¬ ValidChoices S_seq c} = 0 :=
      ae_iff.mp (ae_validChoices_datasetMeasure v hv S_seq)
    rw [hcomp, measureReal_compl (Set.Finite.measurableSet (Set.toFinite _)),
      huniv, measureReal_def, hnull, ENNReal.toReal_zero, sub_zero]
  have hle_sum : μ.real {c : Fin (4100 + 16000000) → Fin 3 | ValidChoices S_seq c} ≤
      μ.real Bad₁ + μ.real (err4bSigma ⁻¹' Bad₁) :=
    (measureReal_mono hcover (measure_ne_top _ _)).trans (measureReal_union_le _ _)
  rw [hval1, hpre_eq] at hle_sum
  linarith

private lemma err4b_bad2_prob (v : Fin 2 → ℝ) (hv : ∀ i, 0 ≤ v i) (hv1 : v 1 = 1)
    (S_seq : Fin (4100 + 16000000) → Finset (Fin 2))
    (hS_ge : ∀ k : Fin (4100 + 16000000), ¬ (k : ℕ) < 4100 → S_seq k = {1})
    (printedW : (Fin (4100 + 16000000) → Fin 3) → ℝ)
    (hW : ∀ c, printedW c = ∑ k : Fin (4100 + 16000000),
      if c k ∈ (S_seq k).map ⟨Fin.succ, Fin.succ_injective _⟩
        then (totalAttr v (S_seq k))⁻¹ else 0) :
    (datasetMeasure v hv S_seq).real
      {c : Fin (4100 + 16000000) → Fin 3 | printedW c < 2000000} ≤ 1 / 100 := by
  let n₀ : ℕ := 4100
  let M : ℕ := 16000000
  let μ := datasetMeasure v hv S_seq
  let s : Finset (Fin (n₀ + M)) := Finset.univ.filter fun k ↦ n₀ ≤ (k : ℕ)
  let g : Fin 3 → ℝ := fun x ↦ if x = (1 : Fin 2).succ then 1 else 0
  let X : Fin (n₀ + M) → (Fin (n₀ + M) → Fin 3) → ℝ := fun k c ↦ g (c k)
  have hIndep : iIndepFun X μ := by
    dsimp only [μ]; rw [datasetMeasure_def]
    exact iIndepFun_pi (fun _ ↦ Measurable.of_discrete.aemeasurable)
  have hMeas : ∀ k ∈ s, AEMeasurable (X k) μ := fun _ _ ↦ Measurable.of_discrete.aemeasurable
  have hBdd : ∀ k ∈ s, ∀ᵐ c ∂μ, X k c ∈ Set.Icc (0 : ℝ) 1 := fun _ _ ↦
    Filter.Eventually.of_forall fun c ↦ by dsimp only [X, g]; split_ifs <;> norm_num
  have hs_card : s.card = M := by
    have hbij : s.card = (Finset.univ : Finset (Fin M)).card :=
      Finset.card_bij (fun k hk ↦ ⟨k.1 - n₀, by
        have := k.isLt; have := (Finset.mem_filter.mp hk).2; omega⟩)
        (fun _ _ ↦ Finset.mem_univ _)
        (fun k₁ hk₁ k₂ hk₂ heq ↦ by
          have h1 := (Finset.mem_filter.mp hk₁).2
          have h2 := (Finset.mem_filter.mp hk₂).2
          have hval := congrArg Fin.val heq
          dsimp only at hval
          exact Fin.ext (by omega))
        (fun j _ ↦ ⟨⟨n₀ + j.1, by omega⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩,
          Fin.ext (by simp)⟩)
    simpa using hbij
  have hmean : ∀ k ∈ s, μ[X k] = 1 / 2 := fun k hk ↦ by
    have hk_ge : n₀ ≤ (k : ℕ) := (Finset.mem_filter.mp hk).2
    have hS : S_seq k = {1} := hS_ge k (by omega)
    have hmp : MeasurePreserving (Function.eval k) μ (mnlPMF v hv (S_seq k)).toMeasure := by
      dsimp only [μ]; rw [datasetMeasure_def]
      exact measurePreserving_eval (fun m ↦ (mnlPMF v hv (S_seq m)).toMeasure) k
    have hint : μ[X k] = ∫ x, g x ∂(mnlPMF v hv (S_seq k)).toMeasure := by
      dsimp only [X]
      rw [← hmp.map_eq, integral_map Measurable.of_discrete.aemeasurable
        Measurable.of_discrete.aestronglyMeasurable]
    rw [hint, integral_fintype Integrable.of_finite]
    have hterm : ∀ x : Fin 3,
        ((mnlPMF v hv (S_seq k)).toMeasure).real {x} • g x =
          if x = (1 : Fin 2).succ then (1 / 2 : ℝ) else 0 := fun x ↦ by
      rw [smul_eq_mul, measureReal_def,
        PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), toReal_mnlPMF_apply]
      dsimp only [g]
      split_ifs with hx
      · rw [hx, hS, mnlWeight_succ_of_mem v (by decide : (1 : Fin 2) ∈ ({1} : Finset (Fin 2)))]
        simp [totalAttr_def, hv1]; norm_num
      · simp
    simp_rw [hterm]
    rw [Finset.sum_ite_eq', ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_univ _) h]
  have hsum_mean : ∑ k ∈ s, μ[X k] = 8000000 := by
    rw [Finset.sum_congr rfl hmean, Finset.sum_const, hs_card, nsmul_eq_mul]
    dsimp only [M]; norm_num
  have hlow : ∀ c, (1 / 2 : ℝ) * ∑ k ∈ s, X k c ≤ printedW c := fun c ↦ by
    have h1 : ∑ k ∈ s, (1 / 2 : ℝ) * X k c ≤
        ∑ k ∈ s, (if c k ∈ (S_seq k).map ⟨Fin.succ, Fin.succ_injective _⟩
          then (totalAttr v (S_seq k))⁻¹ else 0) := by
      refine Finset.sum_le_sum fun k hk ↦ ?_
      have hk_ge : n₀ ≤ (k : ℕ) := (Finset.mem_filter.mp hk).2
      have hS : S_seq k = {1} := hS_ge k (by omega)
      dsimp only [X, g]
      split_ifs with hck hmem
      · rw [hS, totalAttr_def]; simp [hv1]; norm_num
      · exfalso; apply hmem; rw [hS, hck]; simp
      · rw [mul_zero]; exact inv_nonneg.mpr (totalAttr_pos hv (S_seq k)).le
      · rw [mul_zero]
    have h2 : ∑ k ∈ s, (if c k ∈ (S_seq k).map ⟨Fin.succ, Fin.succ_injective _⟩
          then (totalAttr v (S_seq k))⁻¹ else 0) ≤ printedW c := by
      rw [hW c]
      refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun k _ _ ↦ ?_
      split_ifs
      · exact inv_nonneg.mpr (totalAttr_pos hv (S_seq k)).le
      · exact le_rfl
    rw [Finset.mul_sum]
    exact h1.trans h2
  have hsub : {c : Fin (n₀ + M) → Fin 3 | printedW c < 2000000} ⊆
      {c | ∑ k ∈ s, X k c ≤ (1 - 1 / 2) * 8000000} := fun c hc ↦ by
    have hc' : printedW c < 2000000 := hc
    change ∑ k ∈ s, X k c ≤ (1 - 1 / 2) * 8000000
    linarith [hlow c]
  have hchern := hIndep.measureReal_sum_le_one_sub_mul_le_exp hMeas hBdd
    (by norm_num : (0 : ℝ) ≤ 1 / 2)
  dsimp only [μ] at hchern ⊢
  rw [hsum_mean] at hchern
  have hexp_le : Real.exp ((-8000000 : ℝ) * (1 / 2) ^ 2 / 2) ≤ 1 / 100 := by
    rw [show (-8000000 : ℝ) * (1 / 2) ^ 2 / 2 = -(1000000 : ℝ) by norm_num, Real.exp_neg]
    exact inv_le_of_inv_le₀ (by norm_num) (by linarith [Real.add_one_le_exp (1000000 : ℝ)])
  exact (measureReal_mono hsub (measure_ne_top _ _)).trans (hchern.trans hexp_le)

private lemma err4b_contra (v : Fin 2 → ℝ) (hv0 : v 0 = 1)
    (S_seq : Fin (4100 + 16000000) → Finset (Fin 2))
    (hS_lt : ∀ k : Fin (4100 + 16000000), (k : ℕ) < 4100 → S_seq k = {0})
    (hS_ge : ∀ k : Fin (4100 + 16000000), ¬ (k : ℕ) < 4100 → S_seq k = {1})
    (η : ℝ) (hη_gt : 3 < η) (hη_lt : η < 4)
    (printedW : (Fin (4100 + 16000000) → Fin 3) → ℝ) :
    {c : Fin (4100 + 16000000) → Fin 3 | ValidChoices S_seq c ∧ tauCount c 0 ≤ 2050} ∩
        {c : Fin (4100 + 16000000) → Fin 3 | printedW c < 2000000}ᶜ ⊆
      {c : Fin (4100 + 16000000) → Fin 3 | 0 < printedW c ∧
        v 0 - vLCB S_seq c η 0 ≤
          8 * Real.sqrt (v 0 * (1 + v 0) * η / printedW c) +
            44 * (1 + v 0) * η / printedW c}ᶜ := by
  let n₀ : ℕ := 4100
  let M : ℕ := 16000000
  intro c ⟨hc₁, hc₂⟩ hcGood
  have hc_val : ValidChoices S_seq c := hc₁.1
  have hτ_le : tauCount c 0 ≤ 2050 := hc₁.2
  have hτ0_eq : tauZeroCount S_seq c 0 = 4100 := by
    rw [tauZeroCount_def]
    have hflt : (Finset.univ.filter fun k : Fin (n₀ + M) ↦
        (0 : Fin 2) ∈ S_seq k ∧ (c k = 0 ∨ c k = (0 : Fin 2).succ)) =
        Finset.univ.filter fun k : Fin (n₀ + M) ↦ (k : ℕ) < n₀ := by
      ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨fun ⟨hk0, _⟩ ↦ ?_, fun hk0 ↦ ?_⟩
      · by_contra hge
        have hS : S_seq k = {1} := hS_ge k hge
        simp [hS] at hk0
      · have hS : S_seq k = {0} := hS_lt k hk0
        refine ⟨by simp [hS], ?_⟩
        have hc1 : c k ≠ (1 : Fin 2).succ := fun h1 ↦ by
          have hmem := (validChoices_iff S_seq c).mp hc_val k 1 h1
          simp [hS] at hmem
        rcases fin3_cases (c k) with hcx | hcx | hcx
        · exact Or.inl hcx
        · exact Or.inr hcx
        · exact absurd hcx hc1
    rw [hflt]
    have hbij : (Finset.univ.filter fun k : Fin (n₀ + M) ↦ (k : ℕ) < n₀).card =
        (Finset.univ : Finset (Fin n₀)).card :=
      Finset.card_bij (fun k hk ↦ ⟨k.1, (Finset.mem_filter.mp hk).2⟩)
        (fun _ _ ↦ Finset.mem_univ _)
        (fun _ _ _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h))
        (fun j _ ↦ ⟨⟨j.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩,
          Fin.ext rfl⟩)
    rw [hbij]; simp [n₀]
  have hpHat_le : pHat S_seq c 0 ≤ 1 / 2 := by
    rw [pHat_def, hτ0_eq, div_le_iff₀ (by norm_num)]
    have : (tauCount c 0 : ℝ) ≤ 2050 := by exact_mod_cast hτ_le
    linarith
  have hpHat_nn : 0 ≤ pHat S_seq c 0 := by
    rw [pHat_def]; exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hpLCB_le : pLCB S_seq c η 0 ≤ 49 / 100 := by
    rw [pLCB_def, hτ0_eq, ite_eq_right_iff.mpr (fun h ↦ absurd h (by decide))]
    rw [max_le_iff]
    refine ⟨by norm_num, ?_⟩
    by_cases hq : pHat S_seq c 0 ≤ 1 / 4
    · have hsq := Real.sqrt_nonneg (2 * pHat S_seq c 0 * (1 - pHat S_seq c 0) * η / 4100)
      have hdiv : 0 ≤ η / (4100 : ℝ) := by linarith
      linarith
    · push Not at hq
      have hvar : 1 / 8 ≤ pHat S_seq c 0 * (1 - pHat S_seq c 0) := by nlinarith
      have hrad : (1 / 100 : ℝ) ^ 2 ≤
          2 * pHat S_seq c 0 * (1 - pHat S_seq c 0) * η / (4100 : ℝ) := by
        have : (1 / 100 : ℝ) ^ 2 ≤ 2 * (1 / 8) * 3 / 4100 := by norm_num
        nlinarith
      have hsq : 1 / 100 ≤ Real.sqrt (2 * pHat S_seq c 0 * (1 - pHat S_seq c 0) * η /
          (4100 : ℝ)) :=
        (Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 100)).symm.trans_le (Real.sqrt_le_sqrt hrad)
      have hdiv : 0 ≤ η / (4100 : ℝ) := by linarith
      linarith
  have hvLCB_le : vLCB S_seq c η 0 ≤ 49 / 51 := by
    rw [vLCB_def, div_le_iff₀ (by linarith)]
    linarith
  have hLHS : 2 / 51 ≤ v 0 - vLCB S_seq c η 0 := by linarith
  have hW_ge : (2000000 : ℝ) ≤ printedW c := not_lt.mp hc₂
  have hRHS_lt : 8 * Real.sqrt (v 0 * (1 + v 0) * η / printedW c) +
      44 * (1 + v 0) * η / printedW c < 2 / 51 := by
    rw [hv0]
    have h1 : 1 * (1 + 1) * η / printedW c ≤ 8 / 2000000 := by
      calc 1 * (1 + 1) * η / printedW c ≤ 8 / printedW c :=
            div_le_div_of_nonneg_right (by linarith) (by linarith)
        _ ≤ 8 / 2000000 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hW_ge
    have hsq : Real.sqrt (1 * (1 + 1) * η / printedW c) ≤ 2 / 1000 := by
      calc Real.sqrt (1 * (1 + 1) * η / printedW c)
          ≤ Real.sqrt ((2 / 1000 : ℝ) ^ 2) := Real.sqrt_le_sqrt (by linarith)
        _ = 2 / 1000 := Real.sqrt_sq (by norm_num)
    have h2 : 44 * (1 + 1) * η / printedW c ≤ 352 / 2000000 := by
      calc 44 * (1 + 1) * η / printedW c ≤ 352 / printedW c :=
            div_le_div_of_nonneg_right (by linarith) (by linarith)
        _ ≤ 352 / 2000000 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hW_ge
    linarith
  linarith [hcGood.2]

/-- **Erratum 4b (`lem:_concentration_2`, `tex/appendix/lemmas.tex:189, 218, 222`, high-probability
failure of `1{i_k ∈ S_k}`)**: even restricting to trajectories where the printed denominator
`W_err(c) = ∑_k 1{i_k ∈ S_k} / (1 + v(S_k))` is strictly positive (no division by zero), adding
frequent trials of an unrelated item `{1}` inflates `W_err` while leaving item `0` unrefined,
causing the printed `1 - 2δ` deviation bound for `i = 0 ∈ S⋆` to hold with probability `< 1 - 2δ`
(`N = 2, K = 1, δ = 1/5, S⋆ = {0}`). -/
theorem erratum_printed_indicator_fails_high_prob :
    let r : Fin 2 → ℝ := ![2, 0]
    let v : Fin 2 → ℝ := ![1, 1]
    let hv : ∀ i, 0 ≤ v i := fun i ↦ by
      rcases fin2_eq_zero_or_one i with rfl | rfl <;> norm_num [v]
    let δ : ℝ := 1 / 5
    let n₀ : ℕ := 4100
    let M : ℕ := 16000000
    let S_seq : Fin (n₀ + M) → Finset (Fin 2) := fun k ↦ if (k : ℕ) < n₀ then {0} else {1}
    let η : ℝ := Real.log (3 * ((2 : ℕ) : ℝ) / δ)
    let printedW : (Fin (n₀ + M) → Fin 3) → ℝ := fun c ↦
      ∑ k : Fin (n₀ + M),
        if c k ∈ (S_seq k).map ⟨Fin.succ, Fin.succ_injective _⟩
          then (totalAttr v (S_seq k))⁻¹ else 0
    IsOptAssortment (constRobustRevenue r v hv (1 / 2)) 1 {0} ∧
      HasItemwiseCoverage v 1 1 δ S_seq {0} ∧
      (datasetMeasure v hv S_seq).real
        {c : Fin (n₀ + M) → Fin 3 | 0 < printedW c ∧
          v 0 - vLCB S_seq c η 0 ≤
            8 * Real.sqrt (v 0 * (1 + v 0) * η / printedW c) +
              44 * (1 + v 0) * η / printedW c} < 1 - 2 * δ := by
  intro r v hv δ n₀ M S_seq η printedW
  have hopt : IsOptAssortment (constRobustRevenue r v hv (1 / 2)) 1 {0} :=
    singleton_opt_const_two_zero (by norm_num [r]) (by norm_num [r]) hv (by norm_num [v])
      (by norm_num)
  have hη_lt : η < 4 := by
    have h30 : (30 : ℝ) < Real.exp 4 := by
      have : (30 : ℝ) < (2.7182818283 : ℝ) ^ 4 := by norm_num
      have h4 := this.trans (pow_lt_pow_left₀ Real.exp_one_gt_d9 (by norm_num) (by norm_num))
      rwa [← Real.exp_nat_mul, Nat.cast_ofNat, mul_one] at h4
    have hlog30 : Real.log 30 < 4 := (Real.log_lt_iff_lt_exp (by norm_num)).mpr h30
    have harg : 3 * ((2 : ℕ) : ℝ) / δ = 30 := by dsimp only [δ]; norm_num
    dsimp only [η]; rw [harg]; exact hlog30
  have hη_gt : 3 < η := by
    have h30 : Real.exp 3 < 30 := by
      have h3 := pow_lt_pow_left₀ Real.exp_one_lt_d9 (Real.exp_pos 1).le (by norm_num : 3 ≠ 0)
      rw [← Real.exp_nat_mul, Nat.cast_ofNat, mul_one] at h3
      exact h3.trans (by norm_num)
    have hlog30 : 3 < Real.log 30 := (Real.lt_log_iff_exp_lt (by norm_num)).mpr h30
    have harg : 3 * ((2 : ℕ) : ℝ) / δ = 30 := by dsimp only [δ]; norm_num
    dsimp only [η]; rw [harg]; exact hlog30
  have hS_lt : ∀ k : Fin (n₀ + M), (k : ℕ) < n₀ → S_seq k = {0} :=
    fun k hk ↦ ite_eq_left_iff.mpr fun h ↦ absurd hk h
  have hS_ge : ∀ k : Fin (n₀ + M), ¬ (k : ℕ) < n₀ → S_seq k = {1} :=
    fun k hk ↦ ite_eq_right_iff.mpr fun h ↦ absurd h hk
  have hobs0 : obsCount S_seq 0 = n₀ := by
    rw [obsCount_def]
    have hbij : (Finset.univ.filter fun k : Fin (n₀ + M) ↦ (0 : Fin 2) ∈ S_seq k).card =
        (Finset.univ : Finset (Fin n₀)).card := by
      refine Finset.card_bij (fun k hk ↦ ⟨(k : ℕ), ?_⟩) ?_ ?_ ?_
      · have hk' := (Finset.mem_filter.mp hk).2
        by_contra hge
        have hS : S_seq k = {1} := hS_ge k hge
        simp [hS] at hk'
      · intro _ _; exact Finset.mem_univ _
      · intro k₁ _ k₂ _ heq; ext; simpa using congrArg Fin.val heq
      · intro j _; refine ⟨⟨j.1, by omega⟩, ?_, by ext; rfl⟩
        simp [S_seq, j.isLt]
    simpa using hbij
  have hcov : HasItemwiseCoverage v 1 1 δ S_seq {0} := by
    rw [hasItemwiseCoverage_iff]
    intro i hi
    rw [Finset.mem_singleton] at hi; subst hi
    refine ⟨by norm_num [v], ?_⟩
    have hv0 : v 0 = 1 := rfl
    have hlog_eq : Real.log (3 * ((2 : ℕ) : ℝ) / δ) = η := rfl
    rw [hv0, hobs0, hlog_eq]
    dsimp only [n₀]
    norm_num
    nlinarith
  let μ := datasetMeasure v hv S_seq
  have huniv : μ.real Set.univ = 1 := by
    rw [measureReal_def, measure_univ, ENNReal.toReal_one]
  let Bad₁ : Set (Fin (n₀ + M) → Fin 3) :=
    {c | ValidChoices S_seq c ∧ tauCount c 0 ≤ 2050}
  have hBad₁_prob : 1 / 2 ≤ μ.real Bad₁ :=
    err4b_bad1_prob v hv rfl S_seq hS_lt hS_ge
  let Bad₂ : Set (Fin (n₀ + M) → Fin 3) := {c | printedW c < 2000000}
  have hBad₂_prob : μ.real Bad₂ ≤ 1 / 100 :=
    err4b_bad2_prob v hv rfl S_seq hS_ge printedW fun _ ↦ rfl
  let Good : Set (Fin (n₀ + M) → Fin 3) :=
    {c | 0 < printedW c ∧ v 0 - vLCB S_seq c η 0 ≤
      8 * Real.sqrt (v 0 * (1 + v 0) * η / printedW c) +
        44 * (1 + v 0) * η / printedW c}
  have hcontra : Bad₁ ∩ Bad₂ᶜ ⊆ Goodᶜ :=
    err4b_contra v rfl S_seq hS_lt hS_ge η hη_gt hη_lt printedW
  have hinter_prob : 49 / 100 ≤ μ.real (Bad₁ ∩ Bad₂ᶜ) := by
    have hcompl_union : (Bad₁ ∩ Bad₂ᶜ)ᶜ = Bad₁ᶜ ∪ Bad₂ := by ext c; simp
    have hprob_u : μ.real (Bad₁ᶜ ∪ Bad₂) ≤ (1 - μ.real Bad₁) + μ.real Bad₂ := by
      have h1 : μ.real Bad₁ᶜ = 1 - μ.real Bad₁ := by
        rw [measureReal_compl (Set.Finite.measurableSet (Set.toFinite _)), huniv]
      linarith [measureReal_union_le (μ := μ) Bad₁ᶜ Bad₂]
    have hcompl_i : μ.real (Bad₁ ∩ Bad₂ᶜ) = 1 - μ.real (Bad₁ ∩ Bad₂ᶜ)ᶜ := by
      rw [measureReal_compl (Set.Finite.measurableSet (Set.toFinite _)), huniv]; ring
    rw [hcompl_union] at hcompl_i
    linarith
  have hGood_le : μ.real Good ≤ 51 / 100 := by
    have hle : μ.real (Bad₁ ∩ Bad₂ᶜ) ≤ μ.real Goodᶜ := measureReal_mono hcontra (measure_ne_top _ _)
    rw [measureReal_compl (Set.Finite.measurableSet (Set.toFinite _)), huniv] at hle
    linarith
  refine ⟨hopt, hcov, ?_⟩
  change μ.real Good < 1 - 2 * δ
  dsimp only [δ]
  linarith

end ErrataCounterexamples

end Papers.arxiv_2602_10696
